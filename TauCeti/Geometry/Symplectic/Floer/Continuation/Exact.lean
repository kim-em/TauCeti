/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cylinders in an exact symplectic manifold

Let $`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold $`M`,
such as the symplectic form of a Liouville domain, of its completion or of a cotangent bundle. The
action of an arbitrary loop $`\gamma` for a time-dependent Hamiltonian $`H` is

$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt`,

with no cap and no reference loop, so it is defined on every component of the free loop space.

A homotopy from $`H_0` to $`H_1` is a $`C^1` family $`G_z`, $`z = (s, t)`, constant in $`s` outside
a compact interval $`[a, b]`: $`G(s, \cdot) = H_0` for $`s \le a` and $`G(s, \cdot) = H_1` for
$`s \ge b`. Its curvature $`\partial_s G` vanishes outside $`[a, b] \times \mathbb{R}`, so along any
$`C^1` map it is integrable over the strip $`\mathbb{R} \times [0, 1]`, with the same integral as
over $`[a, b] \times [0, 1]` ({name}`TauCeti.Floer.integrableOn_univ_prod_fderiv` and
{name}`TauCeti.Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod`, in
{module}`TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy`). A continuation cylinder for $`G`
is a map $`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, solving
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` for almost complex structures tamed by
$`\omega`. If its loops converge in $`C^1` to a loop $`x_0` as $`s \to -\infty` and $`x_1` as
$`s \to \infty`, the energy identity of continuation cylinders over the whole cylinder reads

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s G)(s, t, u(s, t))`,

and since the energy is nonnegative, $`A_{H_1}(x_1) \le A_{H_0}(x_0) - \iint \partial_s G`. This is
the action estimate behind the action filtration of continuation maps: the action at the output end
exceeds the action at the input end by at most $`\delta`, for any of the following bounds $`\delta`
of $`-\iint \partial_s G`:

* $`\delta = 0` for a homotopy monotone in $`s`;
* $`\delta = \int_a^b c` if $`-\partial_s G(s, t, u(s, t)) \le c(s)`, for instance
  $`c(s) = \max (-\partial_s G)(s, \cdot, \cdot)` on a compact manifold;
* $`\delta = \int_0^1 k` for $`G(s, t) = K(\beta(s), t)`, with $`\beta` monotone from $`0` to $`1`
  and $`-\partial_\vartheta K(\vartheta, t, x) \le k(t)`;
* $`\delta = \int_0^1 h + \varepsilon` for such a path with
  $`\partial_\vartheta K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` and
  $`K(0, \cdot) - K(1, \cdot) \le h`, which holds with $`\varepsilon = 0` for the linear path.

These are the exact-form counterparts of the estimates for the capped and contractible actions in
{module}`TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy`. They hold on every component of
the free loop space, as the action filtration of symplectic homology of a Liouville domain requires.
The underlying identities for arbitrary $`s`-dependent families, over rectangles and over the whole
cylinder from the limits of the actions, are in
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction` and
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`:
  the energy identity of a continuation cylinder between asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`:
  the action estimate between the asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_of_monotone_of_mextDeriv_eq)}`IsNondegenerate.neg_pathIntegral_sub_integral_le_of_monotone_of_mextDeriv_eq`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_of_mextDeriv_eq)}`IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_of_mextDeriv_eq`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq)}`IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_add_of_reparam_of_mextDeriv_eq)}`IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_add_of_reparam_of_mextDeriv_eq`:
  the action shift of monotone homotopies, of arbitrary homotopies, of reparametrized paths and of
  paths close to the linear one.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25, stated with the two ends exchanged.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology Interval

namespace TauCeti

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- Along a map whose loops converge in $`C^1` to {lean}`x`, the actions of the loops for a homotopy
that is eventually equal to {lean}`H` converge to the action of {lean}`x` for {lean}`H`. -/
private theorem tendsto_neg_pathIntegral_sub_integral_of_eventually_eq {l : Filter ℝ}
    [l.IsCountablyGenerated] (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    {H : ℝ → M → ℝ} {c : ℝ} (hc : ∀ t, G (c, t) = H t) (hGH : ∀ᶠ s in l, ∀ t, G (s, t) = H t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) l
      (𝓝 (-pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t))) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp))
    (continuous_uncurry_of_eq hG.continuous hc)
    (.of_forall hloop) hlim).congr' (hGH.mono fun s hs ↦ by simp only [hs])

/-- *The energy identity of a continuation cylinder for an exact form.* Let $`\omega = d\alpha` be a
nondegenerate exact two-form on a finite-dimensional manifold and $`G_z`, $`z = (s, t)`, a $`C^1`
homotopy from {lean}`H₀` to {lean}`H₁`, constant outside $`[a, b]`: $`G(s, \cdot) = H_0` for
$`s \le a` and $`G(s, \cdot) = H_1` for $`s \ge b`. Let {lean}`u` be a $`C^2` map, $`1`-periodic in
its second coordinate, solving the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost
complex structures $`J(z)` tamed by {lean}`ω`, whose loops $`u(s, \cdot)` converge in $`C^1` to
loops {lean}`x₀` as $`s \to -\infty` and {lean}`x₁` as $`s \to \infty`, in the sense of
{name}`TauCeti.tendsto_neg_pathIntegral_sub_integral`. Then, for the action
$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt`,

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s G)(s, t, u(s, t))`.
-/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal ((-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) -
        (-pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq hα hG hu hper J
    hJ hfloer (Floer.integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₀ a le_rfl)
      ((eventually_le_atBot a).mono hG₀) (hu.of_le one_le_two) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₁ b le_rfl)
      ((eventually_ge_atTop b).mono hG₁) (hu.of_le one_le_two) hlim₁)

/-- *The action estimate along a continuation cylinder for an exact form.* Under the hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`, the action
$`A_{H_1}(x_1)` of the asymptotic loop at $`s = \infty` is at most the action $`A_{H_0}(x_0)` of the
asymptotic loop at $`s = -\infty` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.le_sub_of_tendsto_of_mextDeriv_eq hα hG hu hper J hJ hfloer
    (Floer.integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₀ a le_rfl)
      ((eventually_le_atBot a).mono hG₀) (hu.of_le one_le_two) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₁ b le_rfl)
      ((eventually_ge_atTop b).mono hG₁) (hu.of_le one_le_two) hlim₁)

/-- *Monotone homotopies do not increase the action.* Under the hypotheses of
{name}`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`, if every
$`s \mapsto G_{(s, t)}(x)` is monotone, then $`A_{H_1}(x_1) \le A_{H_0}(x_0)`. So continuation maps
along monotone homotopies preserve the action filtration. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_of_monotone_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      -pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t) := by
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα hG hG₀ hG₁ hu hper
    J hJ hfloer hlim₀ hlim₁
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG (hu.of_le one_le_two)
    integrableOn_zero fun z _ ↦ neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The action shift of an arbitrary homotopy.* Under the hypotheses of
{name}`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`, if
$`-\partial_s G(s, t, u(s, t)) \le c(s)` on $`[a, b] \times [0, 1]` for a function {lean}`c`
integrable on $`[a, b]`, then $`A_{H_1}(x_1) \le A_{H_0}(x_0) + \int_a^b c`. On a compact manifold
one may take $`c(s) = \max_{t, x} (-\partial_s G)(s, t, x)`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) + ∫ s in Icc a b, c s := by
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα hG hG₀ hG₁ hu hper
    J hJ hfloer hlim₀ hlim₁
  linarith [Floer.neg_setIntegral_fderiv_le_setIntegral hG (hu.of_le one_le_two) hc hGc]

/-- *The action shift of a reparametrized path.* Let $`K_w`, $`w = (\vartheta, t)`, be a $`C^1`
family of Hamiltonians and {lean}`β` a monotone $`C^1` reparametrization with $`\beta = 0` on
$`(-\infty, a]` and $`\beta = 1` on $`[b, \infty)`, so that $`G(s, t) = K(\beta(s), t)` is a
homotopy from $`K(0, \cdot)` to $`K(1, \cdot)`. Under the hypotheses of
{name}`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq` for $`G`, if
$`-\partial_\vartheta K(\beta(s), t, u(s, t)) \le k(t)` on $`[a, b] \times [0, 1]` for a function
{lean}`k` integrable on $`[0, 1]`, then
$`A_{K(1, \cdot)}(x_1) \le A_{K(0, \cdot)}(x_0) + \int_0^1 k`, whatever the profile {lean}`β`. On a
compact manifold one may take
$`k(t) = \max_{\vartheta, x} (-\partial_\vartheta K)(\vartheta, t, x)`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, K (1, t) (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, K (0, t) (x₀ t)) + ∫ t in Icc 0 1, k t := by
  obtain ⟨hab, hG₀, hG₁⟩ := Floer.le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hlim₀ hlim₁
  have hc := Floer.neg_setIntegral_fderiv_reparam_le hK hβ hβm (hu.of_le one_le_two) hab hk hKk
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at hc
  linarith

/-- *The action shift of a path close to the linear one.* Under the hypotheses of
{name}`IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq`, suppose
that $`\partial_\vartheta K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` at
$`(\beta(s), t, u(s, t))` and that $`K(0, t, u(s, t)) - K(1, t, u(s, t)) \le h(t)`, on
$`[a, b] \times [0, 1]`, for a function {lean}`h` integrable on $`[0, 1]`. Then
$`A_{K(1, \cdot)}(x_1) \le A_{K(0, \cdot)}(x_0) + \int_0^1 h + \varepsilon`. A path {lean}`ε`-close
in $`C^1` to the linear path from $`K(0, \cdot)` to $`K(1, \cdot)` satisfies the first hypothesis,
and the linear path itself with $`\varepsilon = 0`. -/
theorem
    IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_add_of_reparam_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, K (1, t) (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, K (0, t) (x₀ t)) + (∫ t in Icc 0 1, h t) + ε := by
  obtain ⟨hab, hG₀, hG₁⟩ := Floer.le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h' := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hlim₀ hlim₁
  linarith [Floer.neg_setIntegral_fderiv_reparam_le_integral_add hK hβ hβm (hβ₀ a le_rfl)
    (hβ₁ b le_rfl) (hu.of_le one_le_two) hab hε hhi hh]

end SmoothTwoForm

end TauCeti
