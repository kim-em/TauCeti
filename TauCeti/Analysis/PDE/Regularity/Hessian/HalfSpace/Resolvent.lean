/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
public import TauCeti.Analysis.Sobolev.Trace.OddReflection
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{2,p}` solutions of $`\mu u - \Delta u = f` on a half-space with zero boundary values

Let $`E` be a finite-dimensional real inner product space, $`1 < p < \infty`, and let
$`H = \{x \mid a < x_1\}` be a half-space of the Euclidean product $`\mathbb{R} \times E`, with
boundary hyperplane $`\{a\} \times E`. This file solves the Dirichlet problem

$`u - \Delta u = f` in $`H`, $`u = 0` on $`\partial H`,

in $`W^{2,p}(H) \cap W^{1,p}_0(H)` for every $`f \in L^p(H)`, where $`\Delta u` is the trace of the
weak Hessian $`D^2u`. The solution operator is the bounded linear map

{forward}`TauCeti.Wkp.halfSpaceDirichletResolventL`, of type $`L^p(H) \to W^{2,p}(H)` (a continuous
$`\mathbb{R}`-linear map).

Its values have zero boundary values
({forward}`TauCeti.Wkp.firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule`) and solve the
equation ({forward}`TauCeti.Wkp.value_sub_trace_halfSpaceDirichletResolventL_ae_eq`), and they are
the only such solutions ({forward}`TauCeti.Wkp.eq_halfSpaceDirichletResolventL`).

The solution is given by an explicit formula
({forward}`TauCeti.Wkp.value_halfSpaceDirichletResolventL_ae`): on $`H` it is $`G_1 \star F`, where
$`G_1` is the heat resolvent kernel {name}`TauCeti.heatResolventKernel` at $`1` and $`F` is the odd
extension of $`f`, $`F(x) = f(x)` on $`H` and $`F(x) = -f(\rho(x))` on the other side, $`\rho` being
the reflection in the boundary hyperplane. The formula does not depend on $`p`, so solutions for
different exponents agree whenever the data do. This is what a fixed-point argument needs in order
to improve the integrability of a strong solution up to a flat boundary portion, as for the
whole-space operator {name}`TauCeti.Wkp.oneSubLaplacianEquiv`.

The same holds for $`\mu u - \Delta u = f` with any $`\mu > 0`, with the heat resolvent kernel
$`G_{\mu}` in place of $`G_1`: a solution exists (in the {name}`TauCeti.Wkp` namespace,
{forward (full := TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_normalHalfSpace)}`exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_normalHalfSpace`),
for every $`1 \le p \le \infty` a function in $`W^{2,p}(H) \cap W^{1,p}_0(H)` with
$`\mu u - \Delta u = 0` vanishes
({forward}`TauCeti.Wkp.eq_zero_of_smul_value_sub_trace_ae_eq_zero_of_normalHalfSpace`), so two
solutions with the same right-hand side coincide
({forward}`TauCeti.Wkp.eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace`), and solutions for two
finite exponents with the same right-hand side agree
({forward}`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace`).

Along the linear isometry {name}`TauCeti.lineOrthogonalIsometry`
({name}`TauCeti.coe_eq_preimage_lineOrthogonalIsometry_symm_normalHalfSpace`) these statements carry
over to every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, of a
finite-dimensional real inner product space $`F`, in the form $`\Delta u - \mu u = f` of the shifted
equations $`\sum_{i,j} a_{ij} \partial_i \partial_j u - \mu u = f`: for $`\mu > 0` and
$`1 < p < \infty` the problem is uniquely solvable in $`W^{2,p}(H) \cap W^{1,p}_0(H)`
({forward}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_inner_lt`),
uniqueness holds for every $`1 \le p \le \infty`
({forward}`TauCeti.Wkp.eq_zero_of_trace_sub_mul_ae_eq_zero_of_inner_lt` and
{forward}`TauCeti.Wkp.eq_of_trace_sub_mul_ae_eq_of_inner_lt`), and the solutions for different
exponents agree on common data
({forward}`TauCeti.Wkp.value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt`). These are the half-space
counterparts of {name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`,
{name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_injective` and
{name}`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`, the starting point of the method of
continuity for shifted equations with variable coefficients on a half-space.

## The argument

* *Existence.* Let $`w \in W^{2,p}(\mathbb{R} \times E)` be the whole-space solution of
  $`\mu w - \Delta w = F` ({name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), whose value
  is $`G_{\mu} \star F`
  ({name}`TauCeti.Wkp.heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq`). Since
  $`G_{\mu}` is radial ({name}`TauCeti.heatResolventKernel_eq_of_norm_eq`) and $`\rho` is an affine
  isometry, $`G_{\mu} \star F` is odd with respect to $`\rho`, like $`F`. An odd function in
  $`W^{1,p}(\mathbb{R} \times E)` restricts to a function in $`W^{1,p}_0(H)`
  ({name}`TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd`), so the restriction of
  $`w` to $`H` is the solution.
* *Uniqueness.* The odd reflection $`v` of a solution $`u \in W^{2,p}(H) \cap W^{1,p}_0(H)` of
  $`\mu u - \Delta u = 0` lies in $`W^{2,p}(\mathbb{R} \times E)`
  ({name}`TauCeti.Wkp.exists_value_ae_eq_sub_comp_normalReflection`), and since the trace is
  invariant under conjugation by the linear part of $`\rho`
  ({name}`TauCeti.traceCLM_ae_eq_sub_comp_normalReflection`), $`\mu v - \Delta v` is the odd
  reflection of $`\mu u - \Delta u = 0`. As $`\mu - \Delta` is injective on
  $`W^{2,p}(\mathbb{R} \times E)` ({name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_injective`),
  $`v = 0`, so $`u = 0`.
* *Agreement across exponents.* As in the uniqueness argument, the odd reflection $`v` of a solution
  with right-hand side $`f` solves $`\mu v - \Delta v = F` on $`\mathbb{R} \times E`, so for every
  $`p < \infty` its value is $`G_{\mu} \star F`
  ({name}`TauCeti.Wkp.heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq`).
* *Other half-spaces.* For $`\nu_1 = \nu / \|\nu\|`, the linear isometry
  $`x \mapsto (\langle x, \nu_1 \rangle, x - \langle x, \nu_1 \rangle \nu_1)` of $`F` onto
  $`\mathbb{R} \times (\mathbb{R} \cdot \nu_1)^{\perp}` maps
  $`\{x \mid c_0 < \langle x, \nu \rangle\}` onto $`\{y \mid c_0 / \|\nu\| < y_1\}`, and the
  transport along it keeps the trace of the Hessian
  ({name}`TauCeti.Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae`).

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  §9.5 and Lemma 9.16 (regularity up to a flat boundary portion, by reflection).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Lemma 9.2 (extension by reflection across a hyperplane).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Odd data -/

section OddExtension

omit [MeasurableSpace E] [BorelSpace E] in
/-- The indicator difference $`x \mapsto g(x) - g(\rho(x))` is odd with respect to the reflection
$`\rho` in the hyperplane $`\{a\} \times E`. -/
private theorem sub_comp_normalReflection_odd (a : ℝ) (g : WithLp 2 (ℝ × E) → ℝ)
    (x : WithLp 2 (ℝ × E)) :
    g (normalReflection E a x) - g (normalReflection E a (normalReflection E a x)) =
      -(g x - g (normalReflection E a x)) := by
  rw [normalReflection_normalReflection]
  ring

/-- *Convolution with the heat resolvent kernel preserves oddness across a hyperplane.* If {lean}`g`
is odd with respect to the reflection $`\rho` in $`\{a\} \times E`, so is $`G_{\lambda} \star g`. -/
private theorem heatResolventKernel_convolution_normalReflection (lam a : ℝ)
    {g : WithLp 2 (ℝ × E) → ℝ} (hg : ∀ x, g (normalReflection E a x) = -g x)
    (x : WithLp 2 (ℝ × E)) :
    (heatResolventKernel lam ⋆ g) (normalReflection E a x) =
      -(heatResolventKernel lam ⋆ g) x := by
  set R := normalLinearReflection E
  -- `ρ x - t = ρ (x - R t)`, because `ρ = R + (2a, 0)` and `R` is an involution.
  have hρ (t : WithLp 2 (ℝ × E)) :
      normalReflection E a x - t = normalReflection E a (x - R t) := by
    simp only [normalReflection_eq_add, map_sub, R, normalLinearReflection_normalLinearReflection]
    abel
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∫ t, heatResolventKernel lam t * g (normalReflection E a x - t)
      = ∫ t, -(heatResolventKernel lam (R t) * g (x - R t)) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only
        rw [hρ, hg, heatResolventKernel_eq_of_norm_eq lam (R.norm_map t).symm]
        ring
    _ = -∫ s, heatResolventKernel lam s * g (x - s) := by
        rw [integral_neg, R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
          fun s => heatResolventKernel lam s * g (x - s)]

/-- The odd extension $`f \mapsto F` from $`L^p(H)` to $`L^p(\mathbb{R} \times E)`, $`F = f` on $`H`
and $`F = -f \circ \rho` on the other side. -/
private def oddExtensionL (a : ℝ) :
    Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (⊤ : Opens (WithLp 2 (ℝ × E)))) :=
  (ContinuousLinearMap.id ℝ _ - (Lp.compMeasurePreservingₗᵢ ℝ (normalReflection E a)
      (measurePreserving_normalReflection_top a)).toContinuousLinearMap).comp
    (extendByZeroLpₗᵢ ℝ volume (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_top)).toContinuousLinearMap

private theorem oddExtensionL_ae (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (oddExtensionL a f : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] fun x =>
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) := by
  set Z := extendByZeroLpₗᵢ ℝ volume
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr le_top) f
  have hZ := coeFn_extendByZeroLpₗᵢ ℝ
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : normalHalfSpace (E := E) a ≤ ⊤)) f
  rw [Measure.ae_restrict_coe_opens_top] at hZ
  have hsub := Lp.coeFn_sub Z (Lp.compMeasurePreservingₗᵢ ℝ (normalReflection E a)
    (measurePreserving_normalReflection_top a) Z)
  have hcomp := Lp.coeFn_compMeasurePreserving Z (measurePreserving_normalReflection_top (E := E) a)
  rw [Measure.ae_restrict_coe_opens_top] at hsub hcomp
  filter_upwards [hsub, hcomp, hZ,
    (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hZ]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  simp only [oddExtensionL, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [h₁, Pi.sub_apply, Lp.compMeasurePreservingₗᵢ_apply, h₂, h₃, h₄]

end OddExtension

/-! ### The solution operator -/

namespace Wkp

/-- *The solution operator of the Dirichlet problem for $`u - \Delta u = f` on a half-space.* For
$`1 < p < \infty` and $`f \in L^p(H)` on $`H = \{x \mid a < x_1\}`,
{forward}`TauCeti.Wkp.halfSpaceDirichletResolventL` applied to {lean}`hp`, {lean}`hp_top`, {lean}`a`
and $`f` is the unique $`u \in W^{2,p}(H)` with zero boundary values solving $`u - tr D^2u = f`
almost everywhere on $`H`
({forward}`TauCeti.Wkp.firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule`,
{forward}`TauCeti.Wkp.value_sub_trace_halfSpaceDirichletResolventL_ae_eq` and
{forward}`TauCeti.Wkp.eq_halfSpaceDirichletResolventL`). Its value is the convolution of the heat
resolvent kernel with the odd extension of $`f`
({forward}`TauCeti.Wkp.value_halfSpaceDirichletResolventL_ae`). -/
def halfSpaceDirichletResolventL (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ) :
    Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →L[ℝ]
      Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2 :=
  (restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) 2).comp
    ((oneSubLaplacianEquiv (E := WithLp 2 (ℝ × E)) hp hp_top).symm.toContinuousLinearMap.comp
      (oddExtensionL a))

/-- The whole-space solution of $`w - \Delta w = F` restricts to
{name}`halfSpaceDirichletResolventL`. -/
private theorem halfSpaceDirichletResolventL_apply (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    halfSpaceDirichletResolventL hp hp_top a f =
      restrictL le_top 2 ((oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)) :=
  (rfl)

/-- The value of the whole-space solution of $`w - \Delta w = F` is $`G_1 \star F`. -/
private theorem value_oneSubLaplacianEquiv_symm_oddExtensionL_ae (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (value 2 ((oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      heatResolventKernel 1 ⋆ fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x) := by
  rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _)
    (oddExtensionL_ae a f)]
  exact value_oneSubLaplacianEquiv_symm_ae hp hp_top _

/-- *The value of the half-space solution.* On $`H`, the value of
{lean}`halfSpaceDirichletResolventL hp hp_top a f` is $`G_1 \star F`, where $`G_1` is the heat
resolvent kernel at $`1` and $`F` is the odd extension of {lean}`f` across the boundary hyperplane:
$`F = f` on $`H` and $`F = -f \circ \rho` on the other side, $`\rho` being the reflection in
$`\{a\} \times E`. -/
theorem value_halfSpaceDirichletResolventL_ae (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (value 2 (halfSpaceDirichletResolventL hp hp_top a f) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
      heatResolventKernel 1 ⋆ fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x) := by
  rw [halfSpaceDirichletResolventL_apply]
  exact (value_restrictL_ae le_top 2 _).trans
    (ae_restrict_of_ae (value_oneSubLaplacianEquiv_symm_oddExtensionL_ae hp hp_top a f))

/-- The restriction to $`H` of a whole-space function whose value is $`G_{\lambda} \star F`, for the
odd extension $`F` of {lean}`f`, has zero boundary values. -/
private theorem firstOrder_restrictL_mem_w1p0Submodule_of_value_ae_eq (hp_top : p ≠ ⊤)
    (lam a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)))
    {w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p 2}
    (hw : (value 2 w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] heatResolventKernel lam ⋆ fun x =>
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x)) :
    firstOrder 1 (restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) 2 w) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  -- The value of `w` is `G_λ ⋆ F`, which is odd with respect to `ρ` because `F` is.
  have hodd : ∀ᵐ x ∂volume, W1p.value (lowerOrder 1 w) (normalReflection E a x) =
      -W1p.value (lowerOrder 1 w) x := by
    rw [value_lowerOrder_one]
    filter_upwards [hw,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hw]
      with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
    exact heatResolventKernel_convolution_normalReflection lam a
      (sub_comp_normalReflection_odd a _) x
  rw [firstOrder_one, lowerOrder_restrictL, restrictL_one]
  exact W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd hp_top a _ hodd

/-- The restriction to $`H` of a whole-space solution of $`\mu w - \Delta w = F`, for the odd
extension $`F` of {lean}`f`, solves $`\mu u - tr D^2u = f` almost everywhere on $`H`. -/
private theorem smul_value_sub_trace_restrictL_ae_eq (μ a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)))
    {w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p 2}
    (hw : ∀ᵐ x, μ * value 2 w x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 w x) =
      oddExtensionL a f x) :
    (fun x => μ * value 2 (restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) 2 w) x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (iteratedGradient 1 (restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) 2 w) x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f := by
  have hH : MeasurableSet (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) a).isOpen.measurableSet
  -- On the whole space, `μ w - Δw = F`, and `F = f` on `H`.
  filter_upwards [value_restrictL_ae le_top 2 w, iteratedGradient_restrictL_ae le_top 1 w,
    ae_restrict_of_ae hw, ae_restrict_of_ae (oddExtensionL_ae a f), ae_restrict_mem hH]
    with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₂, h₃, h₄, indicator_of_mem hx,
    indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), sub_zero]

/-- *The half-space solution has zero boundary values*: the first-order part of
{lean}`halfSpaceDirichletResolventL hp hp_top a f` lies in $`W^{1,p}_0(H)`. -/
theorem firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    firstOrder 1 (halfSpaceDirichletResolventL hp hp_top a f) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  rw [halfSpaceDirichletResolventL_apply]
  exact firstOrder_restrictL_mem_w1p0Submodule_of_value_ae_eq hp_top 1 a f
    (value_oneSubLaplacianEquiv_symm_oddExtensionL_ae hp hp_top a f)

/-- *The half-space solution solves $`u - \Delta u = f`*: for $`u` equal to
{lean}`halfSpaceDirichletResolventL hp hp_top a f`, $`u - tr D^2u = f` almost everywhere on $`H`. -/
theorem value_sub_trace_halfSpaceDirichletResolventL_ae_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (fun x => value 2 (halfSpaceDirichletResolventL hp hp_top a f) x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (iteratedGradient 1 (halfSpaceDirichletResolventL hp hp_top a f) x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f := by
  have h := oneSubLaplacianL_ae ((oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f))
  rw [oneSubLaplacianL_oneSubLaplacianEquiv_symm] at h
  rw [halfSpaceDirichletResolventL_apply]
  simpa only [one_mul] using smul_value_sub_trace_restrictL_ae_eq 1 a f (by
    filter_upwards [h] with x hx
    rw [one_mul, ← hx])

/-- *The Dirichlet problem for $`\mu u - \Delta u = f` on a half-space.* For $`1 < p < \infty`,
$`\mu > 0` and $`f \in L^p(H)` on $`H = \{x \mid a < x_1\}`, some $`u \in W^{2,p}(H)` whose
first-order part lies in $`W^{1,p}_0(H)` solves $`\mu u - tr D^2u = f` almost everywhere on $`H`.
Its value on $`H` is $`G_{\mu} \star F`, where $`G_{\mu}` is the heat resolvent kernel at {lean}`μ`
and $`F` is the odd extension of {lean}`f` across the boundary hyperplane, $`F = f` on $`H` and
$`F = -f \circ \rho` on the other side; the formula does not depend on {lean}`p`. By
{forward}`TauCeti.Wkp.eq_zero_of_smul_value_sub_trace_ae_eq_zero_of_normalHalfSpace` the solution is
unique. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_normalHalfSpace
    (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    ∃ u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2,
      firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p ∧
      (fun x => μ * value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
        =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f ∧
      (value 2 u : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
        heatResolventKernel μ ⋆ fun x =>
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
            (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
              (normalReflection E a x) := by
  obtain ⟨w, hw⟩ := smul_valueL_sub_laplacianL_surjective hp hp_top hμ (oddExtensionL a f)
  have hval := heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top hμ w
  rw [hw, convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _)
    (oddExtensionL_ae a f)] at hval
  exact ⟨restrictL le_top 2 w,
    firstOrder_restrictL_mem_w1p0Submodule_of_value_ae_eq hp_top μ a f hval.symm,
    smul_value_sub_trace_restrictL_ae_eq μ a f (by
      filter_upwards [(smul_valueL_sub_laplacianL_ae μ w).filter_mono
        Measure.ae_le_ae_restrict_coe_opens_top] with x hx
      rw [← hx, hw]),
    (value_restrictL_ae le_top 2 w).trans (ae_restrict_of_ae hval.symm)⟩

/-! ### Uniqueness -/

/-- The odd reflection $`v` of a function $`u \in W^{2,p}(H)` with zero boundary values, on
$`H = \{x \mid a < x_1\}`, satisfies $`\mu v - \Delta v = G` on the whole space, where $`G` is the
odd extension of $`\mu u - tr D^2u = g`. -/
private theorem exists_value_ae_eq_and_smul_valueL_sub_laplacianL_ae_eq {a μ : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    {g : WithLp 2 (ℝ × E) → ℝ}
    (heq : (fun x => μ * value 2 u x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] g) :
    ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p 2,
      (value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator (value 2 u) x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator (value 2 u)
            (normalReflection E a x)) ∧
      ((μ • valueL 2 v - valueL 0 (laplacianL 0 v) :
          Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
            (⊤ : Opens (WithLp 2 (ℝ × E))))) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator g x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator g
            (normalReflection E a x) := by
  set H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hH : MeasurableSet H := (normalHalfSpace (E := E) a).isOpen.measurableSet
  obtain ⟨v, hv, hvD⟩ := exists_value_ae_eq_sub_comp_normalReflection u hu
  -- `k` is `μ u - Δu`, extended by zero off `H`; it agrees with `g` on `H`.
  set k : WithLp 2 (ℝ × E) → ℝ := H.indicator fun x =>
    μ * value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x)
  have hk : k =ᵐ[volume] H.indicator g := (ae_eq_restrict_iff_indicator_ae_eq hH).1 heq
  have hkI (y : WithLp 2 (ℝ × E)) : μ * H.indicator (value 2 u) y -
      H.indicator (fun x => traceCLM ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x)) y = k y := by
    by_cases hy : y ∈ H
    · simp only [k, indicator_of_mem hy, traceCLM_apply]
    · simp only [k, indicator_of_notMem hy, mul_zero, sub_zero]
  -- `μ v - Δv` is the odd reflection `k - k ∘ ρ` of `μ u - Δu`, since `tr (R ∘ M ∘ R) = tr M`.
  refine ⟨v, hv, ?_⟩
  have hvL := smul_valueL_sub_laplacianL_ae μ v
  rw [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply] at hvL
  filter_upwards [hvL.filter_mono Measure.ae_le_ae_restrict_coe_opens_top, hv,
    traceCLM_ae_eq_sub_comp_normalReflection hvD, hk,
    (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hk]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, Pi.sub_apply] at h₃ h₄ h₅
  rw [h₁, h₂, ← traceCLM_apply, h₃]
  linear_combination hkI x - hkI (normalReflection E a x) + h₄ - h₅

/-- *Uniqueness for the Dirichlet problem for $`\mu u - \Delta u` on a half-space.* For every
$`\mu > 0` and every $`1 \le p \le \infty`, a function $`u \in W^{2,p}(H)` on
$`H = \{x \mid a < x_1\}` whose first-order part lies in $`W^{1,p}_0(H)` and which solves
$`\mu u - tr D^2u = 0` almost everywhere on $`H` vanishes. -/
theorem eq_zero_of_smul_value_sub_trace_ae_eq_zero_of_normalHalfSpace {a μ : ℝ} (hμ : 0 < μ)
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (heq : (fun x => μ * value 2 u x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] 0) :
    u = 0 := by
  have hH : MeasurableSet (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) a).isOpen.measurableSet
  obtain ⟨v, hv, hv0⟩ := exists_value_ae_eq_and_smul_valueL_sub_laplacianL_ae_eq hu heq
  -- `μ v - Δv` is the odd reflection of `0`, so `v = 0`.
  have hv' : v = 0 := smul_valueL_sub_laplacianL_injective hμ (by
    rw [map_zero, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    refine Lp.ext ?_
    rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    filter_upwards [hv0,
      (Lp.coeFn_zero ℝ p _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top] with x h₁ h₂
    rw [h₁, h₂]
    simp)
  subst hv'
  -- On `H`, the value of `v = 0` is that of `u`.
  refine ext 2 (Lp.ext ?_)
  have h0 := (value_zero_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (Omega := ⊤) (p := p)
    2).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_of_ae h0, ae_restrict_mem hH,
    value_zero_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (Omega := normalHalfSpace a)
      (p := p) 2] with x h₁ h₂ hx h₃
  rw [Pi.zero_apply] at h₂ h₃
  rw [h₂, indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    sub_zero] at h₁
  rw [h₃, ← h₁]

/-- *Two solutions of $`\mu u - \Delta u = f` on a half-space coincide.* For $`\mu > 0` and every
$`1 \le p \le \infty`, two functions $`u, v \in W^{2,p}(H)` on $`H = \{x \mid a < x_1\}` whose
first-order parts lie in $`W^{1,p}_0(H)` and with $`\mu u - tr D^2u = \mu v - tr D^2v` almost
everywhere on $`H` are equal. -/
theorem eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace {a μ : ℝ} (hμ : 0 < μ)
    {u v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (hv : firstOrder 1 v ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (h : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      μ * value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x) =
        μ * value 2 v x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 v x)) :
    u = v := by
  refine sub_eq_zero.1 (eq_zero_of_smul_value_sub_trace_ae_eq_zero_of_normalHalfSpace hμ ?_ ?_)
  · rw [firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.sub_mem _ hu hv
  · filter_upwards [Lp.coeFn_sub (value 2 u) (value 2 v), iteratedGradient_sub 1 u v ▸
      Lp.coeFn_sub (iteratedGradient 1 u) (iteratedGradient 1 v), h] with x h₁ h₂ h₃
    rw [value_sub, h₁, h₂, Pi.sub_apply, Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, map_sub,
      Pi.zero_apply]
    linear_combination h₃

/-- *The half-space solution is the only one.* For $`1 < p < \infty`, every $`u \in W^{2,p}(H)` on
$`H = \{x \mid a < x_1\}` whose first-order part lies in $`W^{1,p}_0(H)` and which solves
$`u - tr D^2u = f` almost everywhere on $`H` is {lean}`halfSpaceDirichletResolventL hp hp_top a f`.
-/
theorem eq_halfSpaceDirichletResolventL (hp : 1 < p) (hp_top : p ≠ ⊤) {a : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    {f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (heq : (fun x => value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f) :
    u = halfSpaceDirichletResolventL hp hp_top a f := by
  refine eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace one_pos hu
    (firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule hp hp_top a f) ?_
  filter_upwards [heq, value_sub_trace_halfSpaceDirichletResolventL_ae_eq hp hp_top a f]
    with x h₁ h₂
  rw [one_mul, one_mul]
  exact h₁.trans h₂.symm

/-- A solution of $`\mu u - \Delta u = f` with zero boundary values has the value $`G_{\mu} \star F`
on $`H`, for the odd extension $`F` of {lean}`f`. -/
private theorem value_ae_eq_heatResolventKernel_convolution (hp_top : p ≠ ⊤)
    {μ : ℝ} (hμ : 0 < μ) {a : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    {f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (heq : (fun x => μ * value 2 u x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f) :
    (value 2 u : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
      heatResolventKernel μ ⋆ fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x) := by
  have hH : MeasurableSet (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) a).isOpen.measurableSet
  -- The odd reflection `v` of `u` solves `μ v - Δv = F`, so its value is `G_μ ⋆ F`.
  obtain ⟨v, hv, hvf⟩ := exists_value_ae_eq_and_smul_valueL_sub_laplacianL_ae_eq hu heq
  have hval := heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top hμ v
  rw [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hvf] at hval
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_of_ae hval, ae_restrict_mem hH]
    with x h₁ h₂ hx
  rw [indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    sub_zero] at h₁
  rw [h₂, h₁]

/-- *Solutions of $`\mu u - \Delta u = f` on a half-space agree across exponents.* Let
$`1 \le p, r < \infty` and $`\mu > 0`. If $`u \in W^{2,p}(H)` and $`v \in W^{2,r}(H)` on
$`H = \{x \mid a < x_1\}` have first-order parts in $`W^{1,p}_0(H)` and $`W^{1,r}_0(H)`, and
$`\mu u - tr D^2u = \mu v - tr D^2v` almost everywhere on $`H`, then $`u = v` almost everywhere on
$`H`: both are $`G_{\mu} \star F` there, for the odd extension $`F` of the common right-hand side.
-/
theorem value_ae_eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) {a : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    {v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (hv : firstOrder 1 v ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) r)
    (h : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      μ * value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x) =
        μ * value 2 v x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 v x)) :
    (value 2 u : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
      value 2 v := by
  set H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hH : MeasurableSet H := (normalHalfSpace (E := E) a).isOpen.measurableSet
  set f := (μ • valueL 2 - valueL 0 ∘L laplacianL 0 :
    Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2 →L[ℝ] _) u
  set g := (μ • valueL 2 - valueL 0 ∘L laplacianL 0 :
    Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2 →L[ℝ] _) v
  have hf := (smul_valueL_sub_laplacianL_ae μ u).symm
  have hg := (smul_valueL_sub_laplacianL_ae μ v).symm
  -- The two right-hand sides agree on `H`, hence so do their odd extensions everywhere.
  have hfg : (f : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict H] g := by
    filter_upwards [hf, h, hg] with x h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  have hI := (ae_eq_restrict_iff_indicator_ae_eq hH).1 hfg
  have hF : (fun x => H.indicator f x - H.indicator f (normalReflection E a x)) =ᵐ[volume]
      fun x => H.indicator g x - H.indicator g (normalReflection E a x) := by
    filter_upwards [hI,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hI]
      with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
  refine (value_ae_eq_heatResolventKernel_convolution hp_top hμ hu hf).trans ?_
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hF]
  exact (value_ae_eq_heatResolventKernel_convolution hr_top hμ hv hg).symm

end Wkp

/-! ### Half-spaces $`\{x \mid c_0 < \langle x, \nu \rangle\}` -/

section InnerHalfSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The linear isometry {name}`TauCeti.lineOrthogonalIsometry` maps the normal half-space of
$`\mathbb{R} \times (\mathbb{R} \cdot \nu_1)^{\perp}`, $`\nu_1 = \nu / \|\nu\|`, onto a half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, and it and its inverse preserve the restricted
volumes. -/
private theorem exists_linearIsometryEquiv_measurePreserving_restrict_normalHalfSpace
    {H : Opens F} {ν : F} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) :
    ∃ L : WithLp 2 (ℝ × (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ) ≃ₗᵢ[ℝ] F,
      (normalHalfSpace (E := (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ) (c₀ * ‖ν‖⁻¹) : Set _) = L ⁻¹' H ∧
      MeasurePreserving L
        ((volume : Measure (WithLp 2 (ℝ × (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ))).restrict
          (normalHalfSpace (E := (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ) (c₀ * ‖ν‖⁻¹)))
        ((volume : Measure F).restrict H) ∧
      MeasurePreserving L.symm ((volume : Measure F).restrict H)
        ((volume : Measure (WithLp 2 (ℝ × (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ))).restrict
          (normalHalfSpace (E := (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ) (c₀ * ‖ν‖⁻¹))) := by
  have hHL := coe_eq_preimage_lineOrthogonalIsometry_symm_normalHalfSpace hν hH
  have hWH := coe_normalHalfSpace_eq_preimage_lineOrthogonalIsometry hν hH
  set L := lineOrthogonalIsometry (‖ν‖⁻¹ • ν) (norm_smul_inv_norm hν)
  have hr := L.measurePreserving.restrict_preimage H.isOpen.measurableSet
  have hr₁ := L.symm.measurePreserving.restrict_preimage
    (normalHalfSpace (E := (ℝ ∙ (‖ν‖⁻¹ • ν))ᗮ) (c₀ * ‖ν‖⁻¹)).isOpen.measurableSet
  rw [← hWH] at hr
  rw [← hHL] at hr₁
  exact ⟨L, hWH, hr, hr₁⟩

/-- *Uniqueness for $`\Delta u - \mu u = f` on a half-space of {lean}`F`.* For $`\mu > 0`,
$`1 \le p \le \infty` and a half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`,
of a finite-dimensional real inner product space, two functions $`u, v \in W^{2,p}(H)` whose
first-order parts lie in $`W^{1,p}_0(H)` and with $`tr D^2u - \mu u = tr D^2v - \mu v` almost
everywhere on {lean}`H` are equal. -/
theorem Wkp.eq_of_trace_sub_mul_ae_eq_of_inner_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) {H : Opens F} {ν : F} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {u v : Wkp (volume : Measure F) H p 2}
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p)
    (hv : Wkp.firstOrder 1 v ∈ w1p0Submodule volume H p)
    (h : ∀ᵐ x ∂(volume : Measure F).restrict H,
      LinearMap.trace ℝ F (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x =
        LinearMap.trace ℝ F (Wkp.iteratedGradient 1 v x) - μ * Wkp.value 2 v x) :
    u = v := by
  obtain ⟨L, hWH, hr', -⟩ :=
    exists_linearIsometryEquiv_measurePreserving_restrict_normalHalfSpace hν hH
  -- The transports of `u` and `v` to the normal half-space solve the same equation there.
  refine (Wkp.compLinearIsometryEquiv L.measurePreserving hWH 2).injective
    (Wkp.eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace hμ
      (Wkp.firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule _ hWH hu)
      (Wkp.firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule _ hWH hv) ?_)
  filter_upwards [Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae
      L.measurePreserving hWH μ u,
    Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae
      L.measurePreserving hWH μ v, hr'.quasiMeasurePreserving.ae h] with y h₁ h₂ h₃
  linear_combination h₂ - h₁ - h₃

/-- *Uniqueness for $`\Delta u - \mu u = 0` on a half-space of {lean}`F`.* For $`\mu > 0`,
$`1 \le p \le \infty` and a half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`,
of a finite-dimensional real inner product space, a function $`u \in W^{2,p}(H)` whose first-order
part lies in $`W^{1,p}_0(H)` and which solves $`tr D^2u - \mu u = 0` almost everywhere on {lean}`H`
vanishes. -/
theorem Wkp.eq_zero_of_trace_sub_mul_ae_eq_zero_of_inner_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) {H : Opens F} {ν : F} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {u : Wkp (volume : Measure F) H p 2}
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p)
    (heq : ∀ᵐ x ∂(volume : Measure F).restrict H,
      LinearMap.trace ℝ F (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x = 0) :
    u = 0 :=
  Wkp.eq_of_trace_sub_mul_ae_eq_of_inner_lt hμ hν hH (v := 0) hu
    (by rw [← Wkp.firstOrderL_apply, map_zero]; exact zero_mem _) (by
    filter_upwards [heq, Wkp.value_zero_ae (mu := volume) (Omega := H) (p := p) 2,
      Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero 1 (0 : Wkp (volume : Measure F) H p 2)
        le_rfl (Wkp.value_zero_ae 2)]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, Pi.zero_apply]
    simp)

/-- *The Dirichlet problem for $`\Delta u - \mu u = f` on a half-space.* Let $`1 < p < \infty`,
$`\mu > 0`, and let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, be a half-space of
a finite-dimensional real inner product space {lean}`F`. For every $`f \in L^p(H)` there is exactly
one $`u \in W^{2,p}(H)` whose first-order part lies in $`W^{1,p}_0(H)` and which solves
$`tr D^2u - \mu u = f` almost everywhere on {lean}`H`, where $`D^2u` is the weak Hessian. This is
the starting point of the method of continuity for shifted equations
$`\sum_{i,j} a_{ij} \partial_i \partial_j u - \mu u = f` on a half-space, as $`\Delta - \mu` is for
the whole space ({name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`). -/
theorem Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_inner_lt
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) {H : Opens F}
    {ν : F} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (f : Lp ℝ p ((volume : Measure F).restrict H)) :
    ∃! u : Wkp (volume : Measure F) H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
      ∀ᵐ x ∂(volume : Measure F).restrict H,
        LinearMap.trace ℝ F (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x = f x := by
  refine existsUnique_of_exists_of_unique
    (Wkp.exists_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_preimage
      (lineOrthogonalIsometry (‖ν‖⁻¹ • ν) (norm_smul_inv_norm hν)).symm.measurePreserving
      (coe_eq_preimage_lineOrthogonalIsometry_symm_normalHalfSpace hν hH) μ (fun f' => ?_) f)
    fun u v ⟨hu0, hu⟩ ⟨hv0, hv⟩ => Wkp.eq_of_trace_sub_mul_ae_eq_of_inner_lt hμ hν hH hu0 hv0 (by
      filter_upwards [hu, hv] with x h₁ h₂
      rw [h₁, h₂])
  -- Transport the solution of `μ w - Δw = -f'` on the normal half-space.
  obtain ⟨w, hw0, hweq, -⟩ :=
    Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_normalHalfSpace hp
      hp_top hμ _ (-f')
  refine ⟨w, hw0, ?_⟩
  filter_upwards [hweq, Lp.coeFn_neg f'] with y h₁ h₂
  rw [Pi.neg_apply] at h₂
  linear_combination -h₁ - h₂

/-- *Solutions of $`\Delta u - \mu u = f` on a half-space agree across exponents.* Let
$`1 \le p, r < \infty`, $`\mu > 0`, and let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`,
$`\nu \ne 0`, be a half-space of a finite-dimensional real inner product space {lean}`F`. If
$`u \in W^{2,p}(H)` and $`v \in W^{2,r}(H)` have first-order parts in $`W^{1,p}_0(H)` and
$`W^{1,r}_0(H)` and $`tr D^2u - \mu u = tr D^2v - \mu v` almost everywhere on {lean}`H`, then
$`u = v` almost everywhere on {lean}`H`. So the solution operators of
{name}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_inner_lt`
for different exponents agree on common data. -/
theorem Wkp.value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤) {μ : ℝ}
    (hμ : 0 < μ) {H : Opens F} {ν : F} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {u : Wkp (volume : Measure F) H p 2} {v : Wkp (volume : Measure F) H r 2}
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p)
    (hv : Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r)
    (h : ∀ᵐ x ∂(volume : Measure F).restrict H,
      LinearMap.trace ℝ F (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x =
        LinearMap.trace ℝ F (Wkp.iteratedGradient 1 v x) - μ * Wkp.value 2 v x) :
    (Wkp.value 2 u : F → ℝ) =ᵐ[(volume : Measure F).restrict H] Wkp.value 2 v := by
  obtain ⟨L, hWH, hr', hr₁⟩ :=
    exists_linearIsometryEquiv_measurePreserving_restrict_normalHalfSpace hν hH
  -- Transport both functions to the normal half-space, where they solve the same equation.
  set u' := Wkp.compLinearIsometryEquiv L.measurePreserving hWH 2 u
  set v' := Wkp.compLinearIsometryEquiv L.measurePreserving hWH 2 v
  have huv := Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq_of_normalHalfSpace hp_top hr_top hμ
    (Wkp.firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule _ hWH hu)
    (Wkp.firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule _ hWH hv) (u := u') (v := v') (by
      filter_upwards [Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae
          L.measurePreserving hWH μ u,
        Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae
          L.measurePreserving hWH μ v, hr'.quasiMeasurePreserving.ae h] with y h₁ h₂ h₃
      linear_combination h₂ - h₁ - h₃)
  -- On `H`, `u` and `v` are `u' ∘ e` and `v' ∘ e`.
  have hu' := hr₁.quasiMeasurePreserving.ae
    (Wkp.value_compLinearIsometryEquiv_ae L.measurePreserving hWH 2 u)
  have hv' := hr₁.quasiMeasurePreserving.ae
    (Wkp.value_compLinearIsometryEquiv_ae L.measurePreserving hWH 2 v)
  filter_upwards [hu', hv', hr₁.quasiMeasurePreserving.ae huv] with x h₁ h₂ h₃
  simp only [LinearIsometryEquiv.apply_symm_apply] at h₁ h₂
  rw [← h₁, ← h₂, h₃]

end InnerHalfSpace

end TauCeti
