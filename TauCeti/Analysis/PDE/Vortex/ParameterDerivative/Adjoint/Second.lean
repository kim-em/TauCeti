/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted estimates for the second parameter derivative of the adjoint vortex right inverses

At a smooth plane vortex $`x` with $`L^\infty` class $`a`, let $`Q` be the right inverse of the
gauge-fixed realization $`L_a` with values $`L^2`-orthogonal to its kernel, read as an operator
$`\iota \circ Q` on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values $`\iota` of the fields, with
Hilbert space adjoint $`Q^\dagger`, as in {module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative`.
The weighted Sobolev estimates for $`Q^\dagger` and its first parameter derivative $`(Q^\dagger)'`
are in {module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev`; this file proves
the weighted $`L^2` and Sobolev estimates for the mixed second parameter derivative
$`(Q^\dagger)''`.

Along a family of coefficients $`a(p)`, $`C^2` at $`p_0` with $`a p_0` the class of $`x`, the second
derivative $`(Q^\dagger)''` along $`w` of $`p \mapsto D(Q^\dagger)(p)(v)` is the adjoint of
$`\iota \circ Q''`
({forward (full := TauCeti.Vortex.inner_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply)}`inner_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply`),
so the weighted $`L^2` estimate for $`Q''` at the rate $`-c` gives
$`\|\exp(c \rho)\, (Q^\dagger)''(g)\|_2 \le K (\|a''\|_\infty + \|Da(v)\|_\infty \|Da(w)\|_\infty) \|\exp(c \rho)\, g\|_2`
by duality
({forward (full := TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le)}`exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`),
where $`\rho(z) = \sqrt{1 + |z|^2}` and $`|c| < 1/2`, uniformly at fixed degree $`m` over smooth
vortices with bounded coordinate derivatives of every order whose zeros lie in a fixed disc of
radius $`R_0`. The duality step holds for any almost everywhere strongly measurable real weight
exponent $`\varphi`
({forward (full := TauCeti.Vortex.eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le)}`eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`).

Pairing with the splitting of $`Q''` into its component
$`-Q(Z_2(Q(f)) + Z_v(Q'_w(f)) + Z_w(Q'_v(f)))` orthogonal to the kernel and its kernel component
expresses $`(Q^\dagger)''` through $`Q`, $`Q^\dagger` and the first derivatives:

$`(Q^\dagger)''(g) = Q^\dagger(Q(Z_2(y_0) + Z_v(\pi'_w(y_0)) + Z_w(\pi'_v(y_0))) - Z_2^\dagger(Q^\dagger(g)))`
$`\quad - (Q^\dagger)'_w(Z_v^\dagger(Q^\dagger(g)) + \pi'_v(y_0)) - (Q^\dagger)'_v(Z_w^\dagger(Q^\dagger(g)) + \pi'_w(y_0))`,

where $`y_0` is the kernel element whose values are the $`L^2`-orthogonal projection of $`g` onto
the values of the kernel, $`Z_u = Z(Da(p_0)(u), \cdot)`, $`Z_2 = Z(a'', \cdot)` for the derivative
$`a''` along $`w` of $`p \mapsto Da(p)(v)`, and $`\pi'_u` is the derivative of the orthogonal kernel
projections. For $`|c| < 1/2` and vortices in the same fixed disc whose coordinates have derivatives
bounded by $`B` through order $`k`, if $`Da(p_0)(v)`, $`Da(p_0)(w)` and $`a''` are the $`L^\infty`
classes of smooth fields whose coordinates have derivatives bounded through order $`k` by $`M_v`,
$`M_w` and $`M_2`, the weighted Sobolev estimates for $`Q`, $`Q^\dagger`, $`\pi'_u` and
$`(Q^\dagger)'_u` give
$`\|\exp(c \rho)\, (Q^\dagger)''(g)\|_{H^{k+1}} \le K (M_2 + M_v M_w) \|\exp(c \rho)\, g\|_{H^k}`,
with $`K` depending only on $`m`, $`R_0`, $`B`, $`c` and $`k`
({forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le)}`exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`).
This step uses the weight only through the estimates for $`Q`, $`Q^\dagger`, $`\pi'_u`,
$`(Q^\dagger)'_u` and the projection $`y_0`, so it is stated for any weight $`\exp(c \varphi)`, with
those estimates as hypotheses and a constant depending only on theirs
({forward (full := TauCeti.Vortex.exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le)}`exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`).
Its counterpart with weights centred on the zeros, uniform over the moduli space, is in
{module -checked}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred.Second`.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### The second parameter derivative of the adjoints -/

/-- For a $`C^2` family {lean}`Q` of operators into $`H^1(\mathbb{C})^4`, the mixed second
derivative at {lean}`p₀` along {lean}`w` of $`p \mapsto D((\iota \circ Q(p))^\dagger)(v)(g)` is the
adjoint of $`\iota \circ (D(DQ(\cdot)(v))(p_0)(w))` applied to {lean}`g`. -/
private theorem fderiv_fun_fderiv_adjoint_comp_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p₀ : X}
    {Q : X → Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (hQ2 : ContDiffAt ℝ 2 Q p₀) (v w : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L Q p))
      p v g) p₀ w =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
        fderiv ℝ (fun p ↦ fderiv ℝ Q p v) p₀ w) g := by
  let L := adjointRealCLM.comp
    (compL ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _ _ sobolevFieldValues)
  have hA2 : ContDiffAt ℝ 2 (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L Q p)) p₀ :=
    by simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply, adjointRealCLM_apply,
      compL_apply] using L.contDiff.contDiffAt.comp p₀ hQ2
  have hA' := (hA2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hQ' := (hQ2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply_const_apply₂ hA', fderiv_clm_apply_const_apply hQ']
  simpa only [L, ContinuousLinearMap.comp_apply, adjointRealCLM_apply, compL_apply] using
    congrArg (· g) (L.fderiv_fderiv_comp_apply hQ2 w v)

/-- *The second parameter derivative of the adjoints of the orthogonal right inverses.* Let
{lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, {lean}`a` a family of
$`L^\infty` coefficients, $`C^2` at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`, and
$`Q(p)` the right inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to its kernel,
read as an operator $`\iota \circ Q p` on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values
$`\iota` of the fields. Write $`(Q^\dagger)''` for the derivative at {lean}`p₀` along {lean}`w` of
$`p \mapsto D(Q^\dagger)(p)(v)`, and $`Q''` for that of $`p \mapsto DQ(p)(v)`. Then $`(Q^\dagger)''`
is the adjoint of $`\iota \circ Q''`:
$`\langle (Q^\dagger)''(g), f \rangle = \langle g, \iota(Q''(f)) \rangle`.
-/
theorem inner_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) (v w : X) (g f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ⟪fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g) p₀ w,
        f⟫ =
      ⟪g, sobolevFieldValues (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse
        sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p v f) p₀ w)⟫ := by
  obtain ⟨hQ2, -⟩ := contDiffAt_adjoint_orthogonalRightInverse hx hsol hframe hax ha
  have hQv := ((hQ2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)
  rw [fderiv_fun_fderiv_adjoint_comp_apply hQ2, adjoint_inner_left, ContinuousLinearMap.comp_apply,
    fderiv_clm_apply_const_apply hQv]

/-- *Weighted estimates for the second parameter derivative pass to the adjoints, for any weight.*
Let {lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, {lean}`a` a family of
$`L^\infty` coefficients, $`C^2` at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`, and
$`Q(p)` the right inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to its kernel,
read as an operator $`\iota \circ Q p` on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values
$`\iota` of the fields. Write $`(Q^\dagger)''` and $`Q''` for the derivatives at {lean}`p₀` along
{lean}`w` of $`p \mapsto D(Q^\dagger)(p)(v)` and $`p \mapsto DQ(p)(v)`. Let {lean}`φ` be an almost
everywhere strongly measurable real function with
$`\|\exp(-c \varphi)\, \iota(Q''(f))\|_2 \le C \|\exp(-c \varphi)\, f\|_2` for every $`f`. Then
$`\|\exp(c \varphi)\, (Q^\dagger)''(g)\|_2 \le C \|\exp(c \varphi)\, g\|_2` for every {lean}`g`,
where either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) (v w : X) {φ : ℂ → ℝ} (hφ : AEStronglyMeasurable φ volume)
    {c : ℝ} {C : ℝ≥0∞}
    (hQ : ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
      eLpNorm (fun z ↦ Real.exp (-c * φ z) •
        sobolevFieldValues (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse
          sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p v f) p₀ w) z) 2 volume ≤
        C * eLpNorm (fun z ↦ Real.exp (-c * φ z) • f z) 2 volume)
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) •
      fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
          p₀ w z) 2 volume ≤
      C * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 volume := by
  obtain ⟨hQ2, -⟩ := contDiffAt_adjoint_orthogonalRightInverse hx hsol hframe hax ha
  have hQv := ((hQ2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)
  rw [fderiv_fun_fderiv_adjoint_comp_apply hQ2]
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hQ ⊢
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable
    hφ.restrict _ (fun f ↦ ?_) g
  simpa only [ContinuousLinearMap.comp_apply, ← fderiv_clm_apply_const_apply hQv] using hQ f

/-- *The weighted estimate for the second parameter derivative of the adjoints of the orthogonal
right inverses, uniformly over a window of divisors.* For every degree {lean}`m`, radius {lean}`R₀`
and rate $`|c| < 1/2` there is a constant $`K` with the following property, where
$`\rho(z) = \sqrt{1 + |z|^2}`. Let $`x` be a smooth plane vortex with the degree-{lean}`m` end
framing whose zeros lie in the closed disc of radius {lean}`R₀` and whose coordinates have bounded
derivatives of every order. Let $`a` be a family of $`L^\infty` coefficients, $`C^2` at $`p_0`, with
$`a p_0` the class of $`x`, and let $`Q(p)` be the right inverse of the realization $`L_{a p}` with
values $`L^2`-orthogonal to its kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)`
through the values of the fields. Write $`(Q^\dagger)''` for the derivative at $`p_0` along $`w` of
$`p \mapsto D(Q^\dagger)(p)(v)` and $`a''` for that of $`p \mapsto Da(p)(v)`. Then

$`\|\exp(c \rho)\, (Q^\dagger)''(g)\|_2 \le K (\|a''\|_\infty + \|Da(p_0)(v)\|_\infty \|Da(p_0)(w)\|_\infty) \|\exp(c \rho)\, g\|_2`

for every $`g \in L^2`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
              p₀ w z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le
    m R₀ (c := -c) (by rwa [abs_neg])
  exact ⟨K, fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v w g ↦
    eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le hx hsol hframe hax ha
      v w (by fun_prop) (hK x D hx hbound hsol hframe hD hD₀ hax ha v w) g⟩

/-- *The second derivative of the adjoints of the orthogonal right inverses.* Let {lean}`x` be a
smooth plane vortex with the degree-{lean}`m` end framing, {lean}`a` a family of $`L^\infty`
coefficients, $`C^2` at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`, and $`Q(p)` the right
inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to its kernel, read as an
operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values of the fields. Write
$`(Q^\dagger)'_u` and $`\pi'_u` for the derivatives at {lean}`p₀` along $`u` of the adjoints and of
the orthogonal kernel projections, $`Z_u = Z(Da(p_0)(u), \cdot)`, and $`Z_2 = Z(a'', \cdot)` for the
derivative $`a''` along {lean}`w` of $`p \mapsto Da(p)(v)`. Let {lean}`y₀` be a kernel element of
$`L_{a p_0}` whose values are the $`L^2`-orthogonal projection of {lean}`g` onto the values of the
kernel. Then the derivative $`(Q^\dagger)''` along {lean}`w` of $`p \mapsto D(Q^\dagger)(p)(v)` is

$`(Q^\dagger)''(g) = Q^\dagger(Q(Z_2(y_0) + Z_v(\pi'_w(y_0)) + Z_w(\pi'_v(y_0))) - Z_2^\dagger(Q^\dagger(g)))`
$`\quad - (Q^\dagger)'_w(Z_v^\dagger(Q^\dagger(g)) + \pi'_v(y_0)) - (Q^\dagger)'_v(Z_w^\dagger(Q^\dagger(g)) + \pi'_w(y_0))`.
-/
private theorem fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply_eq {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) (v w : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    {y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy₀ : y₀ ∈ (sobolevGaugeFixedOperator (a p₀)).ker)
    (horth : ∀ y ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) :
    fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g) p₀ w =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
          orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)))
          (sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a p₀))
            (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w)
                (sobolevFieldValues y₀) +
              gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v)
                (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p))) p₀ w y₀)) +
              gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w)
                (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p))) p₀ v y₀)))) -
            ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
              (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w))
              (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
                sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g)) -
        fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
          orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ w
          (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v))
              (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
                sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g) +
            sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a p))) p₀ v y₀)) -
        fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
          orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v
          (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w))
              (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
                sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g) +
            sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a p))) p₀ w y₀)) := by
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  obtain ⟨hT, hsurj, -, hπ⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax hd
  have hT2 : ContDiffAt ℝ 2 (fun p ↦ sobolevGaugeFixedOperator (a p)) p₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp p₀ ha
  refine ext_inner_right ℝ fun f ↦ ?_
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_fun_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w f
  have hpair := hT.inner_fderiv_fun_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w f hy₀
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply hd,
    fderiv_fun_fderiv_sobolevGaugeFixedOperator_comp_apply ha] at hsplit hpair
  rw [inner_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax ha,
    fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax hd,
    fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax hd]
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set S₂ := gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w)
  set Sv := gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v)
  set Sw := gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w)
  set Q'v := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ v
  set Q'w := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ w
  set π'v := fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ v
  set π'w := fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ w
  set Q'' := fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p v f) p₀ w
  set ι := (sobolevFieldValues : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ]
    Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
  -- `g - y₀` is orthogonal to `ι (π Q'' f)`, and `ι (Q'' f - π Q'' f)` to `y₀`.
  have h2 := horth _ (hπ.mem_ker Q'')
  have h3 := hπ.inner_sub_eq_zero Q'' y₀ hy₀
  rw [inner_sub_left] at h2
  rw [map_sub, inner_sub_left] at h3
  -- `ι Q'' f` is `-ι Q (Z₂ (ι Q f) + Z_v (ι Q'_w f) + Z_w (ι Q'_v f))` plus a kernel element.
  rw [← sub_add_cancel Q'' (π Q''), hsplit]
  simp only [map_add, map_neg, inner_add_right, inner_neg_right, inner_sub_left, inner_add_left,
    adjoint_inner_left, ContinuousLinearMap.comp_apply]
  simp only [map_add, inner_add_right] at hpair
  linarith [real_inner_comm (ι y₀) (ι (π Q'')), real_inner_comm (ι (Q f)) (ι (Q (S₂ (ι y₀)))),
    real_inner_comm (ι (Q f)) (ι (Q (Sv (ι (π'w y₀))))),
    real_inner_comm (ι (Q f)) (ι (Q (Sw (ι (π'v y₀))))),
    real_inner_comm (ι (Q'v f)) (ι (π'w y₀)), real_inner_comm (ι (Q'w f)) (ι (π'v y₀))]

/-- *The derivatives of the kernel projections on a kernel element, in Sobolev coordinates, for any
weight.* Let $`\pi'_u` be the derivative at {lean}`p₀` along {lean}`u` of the orthogonal kernel
projections, and suppose that
$`\|\exp(c \varphi)\, \pi'_u(e)\|_{H^{k+1}} \le K_\pi M \|\exp(c \varphi)\, e\|_2` for every $`e`.
If $`\exp(c \varphi) y` has coordinates $`u_0 \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})`,
then $`\exp(c \varphi) \pi'_u y` has coordinates
$`U \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with $`\|U\| \le 4 K_\pi M \|u_0\|`. -/
private theorem exists_inclusionLp_ae_eq_fderiv_orthogonalKerProjection {k : ℕ} {φ : ℂ → ℝ}
    {c Kπ M : ℝ} (hKπ : 0 ≤ Kπ) (hM : 0 ≤ M) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ u : X}
    (hKπb : ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
      ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
            (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a p))) p₀ u e) z) i : ℂ)) ∧
        ‖U‖ ≤ Kπ * M *
          (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume).toReal)
    {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    (hu₀ : ∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) :
    ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p₀ u y) z) i : ℂ)) ∧
      ‖U‖ ≤ 4 * Kπ * M * ‖u₀‖ := by
  -- The weighted `L²` norm of `y` is at most `4 ‖u₀‖`.
  have hn : (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 volume).toReal ≤
      4 * ‖u₀‖ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNorm_le_of_forall_inclusionLp_ae_eq (by positivity) hu₀)
  obtain ⟨U, hU, hUn⟩ := hKπb y (memLp_of_forall_inclusionLp_ae_eq (by positivity) hu₀)
  refine ⟨U, hU, hUn.trans ?_⟩
  calc Kπ * M * _ ≤ Kπ * M * (4 * ‖u₀‖) := by gcongr
    _ = 4 * Kπ * M * ‖u₀‖ := by ring

/-- *The first-derivative terms of the second derivative of the adjoints, for any weight.* For every
order {lean}`k` and all constants {lean}`KA`, {lean}`Kπ`, {lean}`K₁` $`\ge 0` there is a constant
$`K` with the following property. In the setting of
{forward}`exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`, suppose the
estimates for $`Q^\dagger`, for the derivatives $`\pi'_u` of the kernel projections and for the
derivatives $`(Q^\dagger)'_u` of the adjoints hold with the constants {lean}`KA`, {lean}`Kπ` and
{lean}`K₁`. Let $`Da(p_0)(u)` and $`Da(p_0)(u')` be the classes of smooth fields whose coordinates
have derivatives bounded through order {lean}`k` by $`M` and $`M'`, and write
$`Z_{u'} = Z(Da(p_0)(u'), \cdot)`. If $`\exp(c \varphi) g` has coordinates
$`G \colon \operatorname{Fin}(4) \to H^k(\mathbb{C})` and $`\exp(c \varphi) y` has coordinates
$`u_0 \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})`, then
$`\exp(c \varphi)\, (Q^\dagger)'_u(Z_{u'}^\dagger(Q^\dagger(g)) + \pi'_{u'}(y))` has coordinates
$`U \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with
$`\|U\| \le K M M' (\|G\| + \|u_0\|)`. -/
private theorem exists_forall_exists_inclusionLp_ae_eq_fderiv_adjoint_add (k : ℕ)
    {KA Kπ K₁ : ℝ} (hKA : 0 ≤ KA) (hKπ : 0 ≤ Kπ) (hK₁ : 0 ≤ K₁) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X},
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖G‖) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ u e) z) i : ℂ)) ∧
          ‖U‖ ≤ Kπ * M *
            (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume).toReal) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) •
              fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ u
                  g z) i : ℂ)) ∧
          ‖U‖ ≤ K₁ * M * ‖G‖) →
      ∀ (u u' : X) (β β' : ℂ → EuclideanSpace ℝ (Fin 4)) (M M' : ℝ),
      fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      fderiv ℝ a p₀ u' =ᵐ[μ⊤] β' → ContDiff ℝ ∞ β' →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β' z i) z‖ ≤ M') →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∀ (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) →
      ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ u
              (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
                  (fderiv ℝ a p₀ u'))
                (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
                  sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g) +
                sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p))) p₀ u' y)) z) i : ℂ)) ∧
        ‖U‖ ≤ K * M * M' * (‖G‖ + ‖u₀‖) := by
  obtain ⟨Ct, hCt, hCtb⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL k
  refine ⟨K₁ * (Ct * KA + 4 * Kπ), by positivity, ?_⟩
  intro φ c X _ _ a p₀ hKAb hKπb hK₁b u u' β β' M M' hb hβ hβb hb' hβ' hβ'b g G hG y u₀ hu₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hβ'b 0 0 (Nat.zero_le k) 0)
  -- `Z_u'† (Q† g)` and `π'_u' y`, then the estimate for `(Q†)'_u`.
  obtain ⟨ug, hug, hugn⟩ := hKAb g G hG
  obtain ⟨W, hW, hWn⟩ := hCtb _ β' M' c hb' hβ' hβ'b _ ug hug
  obtain ⟨uπ, huπ, huπn⟩ := exists_inclusionLp_ae_eq_fderiv_orthogonalKerProjection hKπ hM'
    (hKπb u' β' M' hb' hβ' hβ'b) hu₀
  obtain ⟨huπn', huπ'⟩ := norm_inclusion_le_and_ae_eq (by linarith : (k : ℝ) ≤ k + 1)
    (Nat.cast_nonneg k) huπ
  obtain ⟨U, hU, hUn⟩ := hK₁b u β M hb hβ hβb _
    (fun i ↦ W i + inclusion (by linarith : (k : ℝ) ≤ k + 1) (uπ i))
    fun i ↦ coeFn_inclusionLp_add_ae_eq_map_add Measure.ae_le_ae_restrict_coe_opens_top
      (Nat.cast_nonneg k) (fun z ↦ (Complex.ofRealCLM.comp
        (EuclideanSpace.proj i)).toAddMonoidHom.comp
          (DistribSMul.toAddMonoidHom _ (Real.exp (c * φ z)))) (hW i) (huπ' i)
  refine ⟨U, hU, hUn.trans ?_⟩
  have hG : ‖G‖ ≤ ‖G‖ + ‖u₀‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hu : ‖u₀‖ ≤ ‖G‖ + ‖u₀‖ := le_add_of_nonneg_left (norm_nonneg _)
  calc K₁ * M * ‖fun i ↦ W i + inclusion (by linarith : (k : ℝ) ≤ k + 1) (uπ i)‖ ≤
        K₁ * M * (Ct * M' * (KA * (‖G‖ + ‖u₀‖)) + 4 * Kπ * M' * (‖G‖ + ‖u₀‖)) := by
        gcongr
        refine (norm_add_le W _).trans ?_
        gcongr
        · exact hWn.trans (by gcongr; exact hugn.trans (by gcongr))
        · exact huπn'.trans (huπn.trans (by gcongr))
    _ = K₁ * (Ct * KA + 4 * Kπ) * M * M' * (‖G‖ + ‖u₀‖) := by ring

/-- *The $`Q` part of the second derivative of the adjoints, for any weight.* For every order
{lean}`k` and all constants {lean}`KQ`, {lean}`Kπ` $`\ge 0` there is a constant $`K` with the
following property. In the setting of
{forward}`exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`, suppose the
estimates for $`Q` and for the derivatives $`\pi'_u` of the kernel projections hold with the
constants {lean}`KQ` and {lean}`Kπ`. If $`\exp(c \varphi) y` has coordinates
$`u_0 \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})`, then
$`\exp(c \varphi)\, (Q(Z_2(y)) + Q(Z_v(\pi'_w(y))) + Q(Z_w(\pi'_v(y))))` has coordinates
$`U \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with
$`\|U\| \le K (M_2 + M_v M_w) \|u_0\|`. -/
private theorem exists_forall_exists_inclusionLp_ae_eq_orthogonalRightInverse_add (k : ℕ)
    {KQ Kπ : ℝ} (hKQ : 0 ≤ KQ) (hKπ : 0 ≤ Kπ) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X},
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (F : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (F i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) f) z)
                i : ℂ)) ∧
          ‖u‖ ≤ KQ * ‖F‖) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ u e) z) i : ℂ)) ∧
          ‖U‖ ≤ Kπ * M *
            (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume).toReal) →
      ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (Mv Mw M₂ : ℝ),
      fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → ContDiff ℝ ∞ βv →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
      fderiv ℝ a p₀ w =ᵐ[μ⊤] βw → ContDiff ℝ ∞ βw →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
      fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ → ContDiff ℝ ∞ β₂ →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
      ∀ (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) →
      ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            (sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w)
                      (sobolevFieldValues y))) +
                sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v)
                    (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection
                      sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p₀ w y)))) +
                sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w)
                    (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection
                      sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p₀ v y)))))
              z) i : ℂ)) ∧
        ‖U‖ ≤ K * (M₂ + Mv * Mw) * ‖u₀‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_holderL k
  refine ⟨KQ * C * (1 + 2 * (4 * Kπ)), by positivity, ?_⟩
  intro φ c X _ _ a p₀ hKQb hKπb v w βv βw β₂ Mv Mw M₂ hbv hβv hβvb hbw hβw hβwb hb₂ hβ₂ hβ₂b y
    u₀ hu₀
  have hMv : 0 ≤ Mv := (norm_nonneg _).trans (hβvb 0 0 (Nat.zero_le k) 0)
  have hMw : 0 ≤ Mw := (norm_nonneg _).trans (hβwb 0 0 (Nat.zero_le k) 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hβ₂b 0 0 (Nat.zero_le k) 0)
  -- `π'_v y` and `π'_w y`, then the `H^k` coordinates of the three arguments of `Q` and the
  -- estimate for `Q`.
  obtain ⟨uπv, huπv, huπvn⟩ := exists_inclusionLp_ae_eq_fderiv_orthogonalKerProjection hKπ hMv
    (hKπb v βv Mv hbv hβv hβvb) hu₀
  obtain ⟨uπw, huπw, huπwn⟩ := exists_inclusionLp_ae_eq_fderiv_orthogonalKerProjection hKπ hMw
    (hKπb w βw Mw hbw hβw hβwb) hu₀
  obtain ⟨W₂, hW₂, hW₂n⟩ := hCb _ β₂ M₂ c hb₂ hβ₂ hβ₂b _ u₀ hu₀
  obtain ⟨Wv, hWv, hWvn⟩ := hCb _ βv Mv c hbv hβv hβvb _ uπw huπw
  obtain ⟨Ww, hWw, hWwn⟩ := hCb _ βw Mw c hbw hβw hβwb _ uπv huπv
  obtain ⟨uS₂, huS₂, huS₂n⟩ := hKQb _ W₂ hW₂
  obtain ⟨uSv, huSv, huSvn⟩ := hKQb _ Wv hWv
  obtain ⟨uSw, huSw, huSwn⟩ := hKQb _ Ww hWw
  let A (i : Fin 4) (z : ℂ) := (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).toAddMonoidHom.comp
    (DistribSMul.toAddMonoidHom _ (Real.exp (c * φ z)))
  refine ⟨uS₂ + uSv + uSw, fun i ↦
    coeFn_inclusionLp_add_ae_eq_map_add Measure.ae_le_ae_restrict_coe_opens_top (by positivity)
      (A i) (coeFn_inclusionLp_add_ae_eq_map_add Measure.ae_le_ae_restrict_coe_opens_top
        (by positivity) (A i) (huS₂ i) (huSv i)) (huSw i), ?_⟩
  calc ‖uS₂ + uSv + uSw‖ ≤ ‖uS₂‖ + ‖uSv‖ + ‖uSw‖ := norm_add₃_le
    _ ≤ KQ * (C * M₂ * ‖u₀‖) + KQ * (C * Mv * (4 * Kπ * Mw * ‖u₀‖)) +
        KQ * (C * Mw * (4 * Kπ * Mv * ‖u₀‖)) := by
        gcongr
        · exact huS₂n.trans (by gcongr)
        · exact huSvn.trans (by gcongr; exact hWvn.trans (by gcongr))
        · exact huSwn.trans (by gcongr; exact hWwn.trans (by gcongr))
    _ = KQ * C * M₂ * ‖u₀‖ + KQ * C * (2 * (4 * Kπ)) * (Mv * Mw) * ‖u₀‖ := by ring
    _ ≤ KQ * C * (M₂ + Mv * Mw) * ‖u₀‖ + KQ * C * (2 * (4 * Kπ)) * (M₂ + Mv * Mw) * ‖u₀‖ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left hM₂
    _ = KQ * C * (1 + 2 * (4 * Kπ)) * (M₂ + Mv * Mw) * ‖u₀‖ := by ring

/-- *The $`Q^\dagger` term of the second derivative of the adjoints, for any weight.* For every
order {lean}`k` and all constants {lean}`KA`, {lean}`KQ`, {lean}`Kπ` $`\ge 0` there is a constant
$`K` with the following property. In the setting of
{forward}`exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`, suppose the
estimates for $`Q^\dagger`, for $`Q` and for the derivatives $`\pi'_u` of the kernel projections
hold with the constants {lean}`KA`, {lean}`KQ` and {lean}`Kπ`. If $`\exp(c \varphi) g` has
coordinates $`G \colon \operatorname{Fin}(4) \to H^k(\mathbb{C})` and $`\exp(c \varphi) y` has
coordinates $`u_0 \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})`, then
$`\exp(c \varphi)\, Q^\dagger(Q(Z_2(y) + Z_v(\pi'_w(y)) + Z_w(\pi'_v(y))) - Z_2^\dagger(Q^\dagger(g)))`
has coordinates $`U \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with
$`\|U\| \le K (M_2 + M_v M_w) (\|G\| + \|u_0\|)`. -/
private theorem exists_forall_exists_inclusionLp_ae_eq_adjoint_sub (k : ℕ) {KA KQ Kπ : ℝ}
    (hKA : 0 ≤ KA) (hKQ : 0 ≤ KQ) (hKπ : 0 ≤ Kπ) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X},
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖G‖) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (F : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (F i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) f) z)
                i : ℂ)) ∧
          ‖u‖ ≤ KQ * ‖F‖) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ u e) z) i : ℂ)) ∧
          ‖U‖ ≤ Kπ * M *
            (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume).toReal) →
      ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (Mv Mw M₂ : ℝ),
      fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → ContDiff ℝ ∞ βv →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
      fderiv ℝ a p₀ w =ᵐ[μ⊤] βw → ContDiff ℝ ∞ βw →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
      fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ → ContDiff ℝ ∞ β₂ →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∀ (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) →
      ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)))
              (sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w)
                      (sobolevFieldValues y))) +
                sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v)
                    (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection
                      sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p₀ w y)))) +
                sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
                  (sobolevGaugeFixedOperator (a p₀))
                  (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w)
                    (sobolevFieldValues (fderiv ℝ (fun p ↦ orthogonalKerProjection
                      sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p₀ v y)))) -
                ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
                  (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w))
                  (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
                    sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g)) z) i : ℂ)) ∧
        ‖U‖ ≤ K * (M₂ + Mv * Mw) * (‖G‖ + ‖u₀‖) := by
  obtain ⟨KS, hKS, hKSb⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_orthogonalRightInverse_add k hKQ hKπ
  obtain ⟨Ct, hCt, hCtb⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL k
  refine ⟨KA * (KS + Ct * KA), by positivity, ?_⟩
  intro φ c X _ _ a p₀ hKAb hKQb hKπb v w βv βw β₂ Mv Mw M₂ hbv hβv hβvb hbw hβw hβwb hb₂ hβ₂ hβ₂b
    g G hG y u₀ hu₀
  have hMv : 0 ≤ Mv := (norm_nonneg _).trans (hβvb 0 0 (Nat.zero_le k) 0)
  have hMw : 0 ≤ Mw := (norm_nonneg _).trans (hβwb 0 0 (Nat.zero_le k) 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hβ₂b 0 0 (Nat.zero_le k) 0)
  have hk1 : (k : ℝ) ≤ k + 1 := by linarith
  -- The `Q` part, `Z₂† (Q† g)`, and the estimate for `Q†`.
  obtain ⟨uS, huS, huSn⟩ := hKSb hKQb hKπb v w βv βw β₂ Mv Mw M₂ hbv hβv hβvb hbw hβw hβwb hb₂
    hβ₂ hβ₂b y u₀ hu₀
  obtain ⟨huSn', huS'⟩ := norm_inclusion_le_and_ae_eq hk1 (Nat.cast_nonneg k) huS
  obtain ⟨ug, hug, hugn⟩ := hKAb g G hG
  obtain ⟨W₂, hW₂, hW₂n⟩ := hCtb _ β₂ M₂ c hb₂ hβ₂ hβ₂b _ ug hug
  obtain ⟨U, hU, hUn⟩ := hKAb _ (fun i ↦ inclusion hk1 (uS i) - W₂ i)
    fun i ↦ coeFn_inclusionLp_sub_ae_eq_map_sub Measure.ae_le_ae_restrict_coe_opens_top
      (Nat.cast_nonneg k) (fun z ↦ (Complex.ofRealCLM.comp
        (EuclideanSpace.proj i)).toAddMonoidHom.comp
          (DistribSMul.toAddMonoidHom _ (Real.exp (c * φ z)))) (huS' i) (hW₂ i)
  refine ⟨U, hU, hUn.trans ?_⟩
  calc KA * ‖fun i ↦ inclusion hk1 (uS i) - W₂ i‖ ≤ KA * (‖uS‖ + ‖W₂‖) := by
        gcongr
        exact (norm_sub_le (fun i ↦ inclusion hk1 (uS i)) W₂).trans (by gcongr)
    _ ≤ KA * (KS * (M₂ + Mv * Mw) * ‖u₀‖ + Ct * M₂ * (KA * ‖G‖)) := by
        gcongr
        exact hW₂n.trans (by gcongr)
    _ ≤ KA * (KS * (M₂ + Mv * Mw) * (‖G‖ + ‖u₀‖) +
        Ct * (M₂ + Mv * Mw) * (KA * (‖G‖ + ‖u₀‖))) := by
        gcongr
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_right (norm_nonneg _)
    _ = KA * (KS + Ct * KA) * (M₂ + Mv * Mw) * (‖G‖ + ‖u₀‖) := by ring

/-- *The weighted Sobolev estimate for the second parameter derivative of the adjoints of the
orthogonal right inverses, for every weight.* For every order {lean}`k` and all constants
{lean}`KA`, {lean}`K₀`, {lean}`KQ`, {lean}`Kπ`, {lean}`K₁` $`\ge 0` there is a constant $`K` with
the following property. Let $`x` be a smooth plane vortex with the degree-$`m` end framing,
$`\exp(c \varphi)` a weight, and $`a` a family of $`L^\infty` coefficients, $`C^2` at $`p_0`, with
$`a p_0` the class of $`x`. Let $`Q(p)` be the right inverse of the realization $`L_{a p}` with
values $`L^2`-orthogonal to its kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)`
through the values of the fields, and write $`\pi'_u` and $`(Q^\dagger)'_u` for the derivatives at
$`p_0` along $`u` of the orthogonal kernel projections and of the adjoints. Suppose that, at $`p_0`
and for every direction $`u` such that $`Da(p_0)(u)` is the class of a smooth field whose
coordinates have derivatives bounded by $`M` through order {lean}`k`,

* $`\|\exp(c \varphi)\, Q^\dagger(g)\|_{H^{k+1}} \le K_A \|\exp(c \varphi)\, g\|_{H^k}`,
* the kernel element $`y_0` whose values are the $`L^2`-orthogonal projection of $`g` onto the
  values of the kernel has $`\|\exp(c \varphi) y_0\|_{H^{k+1}} \le K_0 \|\exp(c \varphi) g\|_{H^k}`,
* $`\|\exp(c \varphi)\, Q(f)\|_{H^{k+1}} \le K_Q \|\exp(c \varphi)\, f\|_{H^k}`,
* $`\|\exp(c \varphi)\, \pi'_u(e)\|_{H^{k+1}} \le K_\pi M \|\exp(c \varphi)\, e\|_2`, and
* $`\|\exp(c \varphi)\, (Q^\dagger)'_u(g)\|_{H^{k+1}} \le K_1 M \|\exp(c \varphi)\, g\|_{H^k}`,

in the sense that the coordinates of the left sides are given by elements of $`H^{k+1}(\mathbb{C})`
with these norms. Write $`(Q^\dagger)''` for the derivative at $`p_0` along $`w` of
$`p \mapsto D(Q^\dagger)(p)(v)`, and suppose that $`Da(p_0)(v)`, $`Da(p_0)(w)` and the derivative
$`a''` along $`w` of $`p \mapsto Da(p)(v)` are the classes of smooth fields whose coordinates have
derivatives bounded through order {lean}`k` by $`M_v`, $`M_w` and $`M_2`. Then

$`\|\exp(c \varphi)\, (Q^\dagger)''(g)\|_{H^{k+1}} \le K (M_2 + M_v M_w) \|\exp(c \varphi)\, g\|_{H^k}`.

The constant depends only on {lean}`k`, {lean}`KA`, {lean}`K₀`, {lean}`KQ`, {lean}`Kπ` and
{lean}`K₁`, not on the weight, the vortex or the family. -/
theorem exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le (k : ℕ)
    {KA K₀ KQ Kπ K₁ : ℝ} (hKA : 0 ≤ KA) (hK₀ : 0 ≤ K₀) (hKQ : 0 ≤ KQ) (hKπ : 0 ≤ Kπ)
    (hK₁ : 0 ≤ K₁) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖G‖) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ y₀ ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
          (∀ y ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
            ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
          ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
            (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
              fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
            ‖u₀‖ ≤ K₀ * ‖G‖) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (F : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (F i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) f) z)
                i : ℂ)) ∧
          ‖u‖ ≤ KQ * ‖F‖) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ u e) z) i : ℂ)) ∧
          ‖U‖ ≤ Kπ * M *
            (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume).toReal) →
      (∀ (u : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ u =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (U i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) •
              fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ u
                  g z) i : ℂ)) ∧
          ‖U‖ ≤ K₁ * M * ‖G‖) →
      ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (Mv Mw M₂ : ℝ),
      fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → ContDiff ℝ ∞ βv →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
      fderiv ℝ a p₀ w =ᵐ[μ⊤] βw → ContDiff ℝ ∞ βw →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
      fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ → ContDiff ℝ ∞ β₂ →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
                p₀ w z) i : ℂ)) ∧
        ‖u‖ ≤ K * (M₂ + Mv * Mw) * ‖G‖ := by
  obtain ⟨K₂, hK₂, hK₂b⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_sub k hKA hKQ hKπ
  obtain ⟨K₃, hK₃, hK₃b⟩ := exists_forall_exists_inclusionLp_ae_eq_fderiv_adjoint_add k hKA hKπ hK₁
  refine ⟨(K₂ + 2 * K₃) * (1 + K₀), by positivity, ?_⟩
  intro φ c m x hx hsol hframe X _ _ a p₀ hax ha hKAb hK₀b hKQb hKπb hK₁b v w βv βw β₂ Mv Mw M₂
    hbv hβv hβvb hbw hβw hβwb hb₂ hβ₂ hβ₂b g G hG
  have hMv : 0 ≤ Mv := (norm_nonneg _).trans (hβvb 0 0 (Nat.zero_le k) 0)
  have hMw : 0 ≤ Mw := (norm_nonneg _).trans (hβwb 0 0 (Nat.zero_le k) 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hβ₂b 0 0 (Nat.zero_le k) 0)
  -- The projection `y₀` of `g` onto the values of the kernel, and the three terms of `(Q†)'' g`.
  obtain ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n⟩ := hK₀b g G hG
  obtain ⟨u₁, hu₁, hu₁n⟩ := hK₂b hKAb hKQb hKπb v w βv βw β₂ Mv Mw M₂ hbv hβv hβvb hbw hβw hβwb
    hb₂ hβ₂ hβ₂b g G hG y₀ u₀ hu₀
  obtain ⟨u₂, hu₂, hu₂n⟩ := hK₃b hKAb hKπb hK₁b w v βw βv Mw Mv hbw hβw hβwb hbv hβv hβvb g G hG
    y₀ u₀ hu₀
  obtain ⟨u₃, hu₃, hu₃n⟩ := hK₃b hKAb hKπb hK₁b v w βv βw Mv Mw hbv hβv hβvb hbw hβw hβwb g G hG
    y₀ u₀ hu₀
  let A (i : Fin 4) (z : ℂ) := (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).toAddMonoidHom.comp
    (DistribSMul.toAddMonoidHom _ (Real.exp (c * φ z)))
  refine ⟨u₁ - u₂ - u₃, fun i ↦
    (coeFn_inclusionLp_sub_ae_eq_map_sub Measure.ae_le_ae_restrict_coe_opens_top (by positivity)
      (A i) (coeFn_inclusionLp_sub_ae_eq_map_sub Measure.ae_le_ae_restrict_coe_opens_top
        (by positivity) (A i) (hu₁ i) (hu₂ i)) (hu₃ i)).trans
      (.of_forall fun z ↦ ?_), ?_⟩
  · rw [fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply_eq hx hsol hframe hax ha v w g hy₀
      horth]
    simp only [map_add]
    rfl
  have hu₀G : ‖G‖ + ‖u₀‖ ≤ (1 + K₀) * ‖G‖ := by linarith
  calc ‖u₁ - u₂ - u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ K₂ * (M₂ + Mv * Mw) * (‖G‖ + ‖u₀‖) + K₃ * Mw * Mv * (‖G‖ + ‖u₀‖) +
        K₃ * Mv * Mw * (‖G‖ + ‖u₀‖) := add_le_add (add_le_add hu₁n hu₂n) hu₃n
    _ = (K₂ * (M₂ + Mv * Mw) + 2 * K₃ * (Mv * Mw)) * (‖G‖ + ‖u₀‖) := by ring
    _ ≤ (K₂ * (M₂ + Mv * Mw) + 2 * K₃ * (M₂ + Mv * Mw)) * ((1 + K₀) * ‖G‖) := by
        gcongr
        linarith
    _ = (K₂ + 2 * K₃) * (1 + K₀) * (M₂ + Mv * Mw) * ‖G‖ := by ring

/-- *The weighted Sobolev estimate for the second parameter derivative of the adjoints of the
orthogonal right inverses, uniformly over a window of divisors.* For every degree {lean}`m`, radius
{lean}`R₀`, bound {lean}`B`, rate $`|c| < 1/2` and order {lean}`k` there is a constant $`K` with the
following property, where $`\rho(z) = \sqrt{1 + |z|^2}`. Let $`x` be a smooth plane vortex with the
degree-{lean}`m` end framing whose zeros lie in the closed disc of radius {lean}`R₀` and whose
coordinates have bounded derivatives of every order, bounded by {lean}`B` through order {lean}`k`.
Let $`a` be a family of $`L^\infty` coefficients, $`C^2` at $`p_0`, with $`a p_0` the class of $`x`,
and let $`Q(p)` be the right inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to
its kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values of the
fields. Write $`(Q^\dagger)''` for the derivative at $`p_0` along $`w` of
$`p \mapsto D(Q^\dagger)(p)(v)` and $`a''` for that of $`p \mapsto Da(p)(v)`. Suppose $`Da(p_0)(v)`,
$`Da(p_0)(w)` and $`a''` are the classes of smooth fields whose coordinates have derivatives bounded
through order {lean}`k` by $`M_v`, $`M_w` and $`M_2`. If the coordinates of $`\exp(c \rho) g` are
given by $`G \colon \operatorname{Fin}(4) \to H^k(\mathbb{C})`, then those of
$`\exp(c \rho)\, (Q^\dagger)''(g)` are given by some
$`u \colon \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K (M_2 + M_v M_w) \|G\|`.
That is,

$`\|\exp(c \rho)\, (Q^\dagger)''(g)\|_{H^{k+1}} \le K (M_2 + M_v M_w) \|\exp(c \rho)\, g\|_{H^k}`,

with $`K` depending only on {lean}`m`, {lean}`R₀`, {lean}`B`, {lean}`c` and {lean}`k`. The weighted
$`L^2` estimate is
{name}`exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`, and
the estimate for any weight is
{name}`exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4))
          (Mv Mw M₂ : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → ContDiff ℝ ∞ βv →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
        fderiv ℝ a p₀ w =ᵐ[μ⊤] βw → ContDiff ℝ ∞ βw →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
        fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ → ContDiff ℝ ∞ β₂ →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
              fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
                  p₀ w z) i : ℂ)) ∧
          ‖u‖ ≤ K * (M₂ + Mv * Mw) * ‖G‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B
      hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq m R₀ B hc k
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B hc k
  obtain ⟨Kπ, hKπ, hKπb⟩ :=
    exists_forall_norm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le m R₀ B
      hc k
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le
      m R₀ B hc k
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le k hKA hK₀ hKQ hKπ
      hK₁
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD hD₀ X _ _ a p₀ hax ha ↦ ?_⟩
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  exact hKb (φ := fun z ↦ √(1 + ‖z‖ ^ 2)) hx hsol hframe hax ha
    (hKAb x D hx hbound hxb hsol hframe hD hD₀ (a p₀) hax)
    (hK₀b x D hx hbound hxb hsol hframe hD hD₀ (a p₀) hax)
    (hKQb x D hx hxb hsol hframe hD hD₀ (a p₀) hax)
    (hKπb x D hx hbound hxb hsol hframe hD hD₀ hax hd)
    (hK₁b x D hx hbound hxb hsol hframe hD hD₀ hax hd)

end TauCeti.Vortex
