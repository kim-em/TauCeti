/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Strip
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Slicing
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Strip operators as trajectory operators on paths of paths

Let $`X` be a real Banach space, $`F_0` and $`F_1` two subspaces of $`X`, $`J` an operator on $`X`
and $`S` from $`\mathbb{R}` to $`L^\infty` on $`(0, 1]` of continuous $`\mathbb{R}`-linear maps from
$`X` to $`X` a path of coefficients. The linear operator

$`D \xi = \partial s \xi + J (\partial t \xi - S(s, t) \xi)`, $`\xi(s, 0) \in F_0`,
$`\xi(s, 1) \in F_1`,

on the strip $`\mathbb{R} \times [0, 1]` has two realizations. On sections, it is the first-order
operator {name}`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` ($`H_1 F_0 F_1`) to $`L^2(\mathbb{R} \times [0, 1], X)`;
this is how the linearized Floer operator along a strip with Lagrangian boundary conditions reads in
a trivialization. On paths of paths, it is the trajectory operator
$`u \mapsto (\iota \circ u)' + A(s) u` of the boundary value operators
$`A(s) = J \left(\frac{d}{dt} - S(s)\right)` ({name}`TauCeti.PathSobolev.boundaryValueOperator`),
from $`L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2((0, 1], X))` to
$`L^2(\mathbb{R}, L^2((0, 1], X))` ({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`,
with $`\iota` the value map {name}`TauCeti.PathSobolev.valueL` for $`F_0` and $`F_1`); in this
form it is Fredholm between nondegenerate chords
({name}`TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL`),
with an index depending only on the two chords.

This file proves that slicing a section into the path of its slices
({name}`TauCeti.StripSobolev.sliceH1L`) intertwines the two realizations
({forward}`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`): the slices of the
$`s`- and $`t`-derivatives are the derivatives of the path of slices, and the slices of
$`S(s, t) \xi` are the coefficients $`S(s)` applied to the slices of $`\xi`. As an identity of
bounded operators, $`\operatorname{sliceLpEquiv} \circ D = T \circ \operatorname{sliceH1L}` for the
trajectory operator $`T`
({forward}`TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`).

Slicing is bounded below ({name}`TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`) and the
slicing of the targets is an isometry, so $`\|D x\| = \|T(\operatorname{sliceH1L}(x))\|`
({forward}`TauCeti.StripSobolev.norm_jetOperator_comp_subtypeL_eq`) and properties of $`T` that only
concern its kernel and its estimates from below pass to $`D`:

* the kernel of $`D` is the preimage under slicing of the kernel of $`T`
  ({forward}`TauCeti.StripSobolev.ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L`);
* a bound $`\|u\| \le C \|T u\|` gives $`\|x\| \le 2 C \|D x\|`
  ({forward}`TauCeti.StripSobolev.norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL`);
* more generally, an estimate $`\|u\| \le C \|T u\| + \|K u\|` with compact error $`K` gives one for
  $`D` ({forward}`TauCeti.StripSobolev.exists_compact_estimate_jetOperator_comp_subtypeL`). The
  operator $`T` has such an estimate, with $`K` a projection onto its kernel, as soon as it has
  finite-dimensional kernel and closed range
  ({name}`ContinuousLinearMap.exists_compact_estimate_of_isClosed_range`), and then $`D` has
  finite-dimensional kernel and closed range as well
  ({forward}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range`,
  {forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range`).

Between two nondegenerate chords, for $`J` invertible and skew-adjoint and $`F_0`, $`F_1` isotropic,
the realization $`D` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` therefore has a finite-dimensional
kernel and a closed range
({forward}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible`,
{forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isInvertible`), and over
a single nondegenerate chord it is bounded below
({forward}`TauCeti.StripSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_isInvertible`).
These are the semi-Fredholm halves of the Fredholm property. Whenever slicing is moreover onto, it
is an isomorphism of Banach spaces ({forward}`TauCeti.StripSobolev.sliceH1Equiv`), and $`D` and $`T`
are then Fredholm together
({forward}`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`)
with the same index
({forward}`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).
Slicing is onto at Lagrangian boundary conditions
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice")}`TauCeti.StripSobolev.surjective_sliceH1L`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice`).

The coefficient field of $`D` enters only through its values on almost every slice, so the
hypotheses on it are stated slice by slice.

## Main definitions

* {forward}`TauCeti.StripSobolev.sliceH1Equiv`: slicing as an isomorphism of Banach spaces, when it
  is onto.

## Main results

* {forward}`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`: the trajectory
  operator of the path of slices of $`x` is the path of slices of $`D x`.
* {forward}`TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`:
  $`\operatorname{sliceLpEquiv} \circ D = T \circ \operatorname{sliceH1L}`.
* {forward}`TauCeti.StripSobolev.ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L`: $`\ker D` is the
  preimage of $`\ker T` under slicing.
* {forward}`TauCeti.StripSobolev.exists_compact_estimate_jetOperator_comp_subtypeL`: a compact-error
  estimate for $`T` gives one for $`D`.
* {forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range`: $`D`
  has closed range when $`T` has closed range and finite-dimensional kernel.
* {forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isInvertible`: the
  strip operator between two nondegenerate chords has closed range on
  $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)`.
* {forward}`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
  {forward}`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`:
  when slicing is onto, $`D` and $`T` are Fredholm together, with the same index.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc. *27*
  (1995), 1–33, §§3–5 (the operator $`\partial s + A(s)` on the common domain
  $`W^{1,2}(\mathbb{R}, H) \cap L^2(\mathbb{R}, W)`, and its application to Cauchy–Riemann operators
  on the strip with Lagrangian boundary conditions).
* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. *28* (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {F₀ F₁ : Submodule ℝ X} {J : X →L[ℝ] X} {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁}
  {M : ℝ × ℝ → X × X × X →L[ℝ] X} {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}

/-- *Slicing intertwines the strip operator with the trajectory operator.* Let {lean}`M` be an
essentially bounded coefficient field on jets which, on almost every slice $`\{s\} \times (0, 1]`,
is the coefficient field of $`D = \partial s + J (\partial t - S(s, t))`, for a path {lean}`S` of
coefficients in $`L^\infty` on $`(0, 1]` of continuous $`\mathbb{R}`-linear maps from $`X` to $`X`,
and let {lean}`AL` be the $`L^\infty` class of the boundary value operators
$`A(s) = J \left(\frac{d}{dt} - S(s)\right)`. For $`x \in W^{1,2}_F(\mathbb{R} \times [0, 1], X)`,
the trajectory operator $`u \mapsto (\iota \circ u)' + A(s) u` of the path of slices of {lean}`x` is
the path of slices of $`D x`. -/
theorem familyDomainTrajectoryOperator_sliceH1L_ae_eq (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    (x : H1 F₀ F₁) :
    WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL
        (sliceH1L F₀ F₁ x)
      =ᵐ[μ₀] sliceLpₗᵢ ENNReal.ofNat_ne_top (jetOperator 2 stripMeasure M x) := by
  -- On almost every slice, `D x` is `ξ_s + J (ξ_t - S(s, t) ξ)` in the components of `x`.
  have hD : ∀ᵐ s, ∀ᵐ t ∂μ₁, jetOperator 2 stripMeasure M x (s, t) = derivSL F₀ F₁ 2 x (s, t) +
      J (derivTL F₀ F₁ 2 x (s, t) - S s t (valueL F₀ F₁ 2 x (s, t))) := by
    filter_upwards [hM,
      ae_ae_of_ae_stripMeasure (coeFn_jetOperator hMb (x : Lp (X × X × X) 2 stripMeasure)),
      ae_ae_of_ae_stripMeasure (coeFn_valueL x), ae_ae_of_ae_stripMeasure (coeFn_derivSL x),
      ae_ae_of_ae_stripMeasure (coeFn_derivTL x)] with s hMs hDs hvs hss hts
    filter_upwards [hMs, hDs, hvs, hss, hts] with t hMt hDt hvt hst htt
    rw [hDt, hMt, hvt, hst, htt]
  filter_upwards [WeakDerivStep.familyDomainTrajectoryOperator_apply_ae _ AL (sliceH1L F₀ F₁ x),
    hAL, ae_restrict_of_ae (ae_weakFDeriv_sliceH1L_apply_one x),
    ae_restrict_of_ae (ae_valueL_prev_sliceH1L x), ae_restrict_of_ae (ae_derivL_prev_sliceH1L x),
    ae_restrict_of_ae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (jetOperator 2 stripMeasure M x)),
    ae_restrict_of_ae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x)),
    ae_restrict_of_ae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x)),
    ae_restrict_of_ae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x)),
    ae_restrict_of_ae hD] with s hT hA hw hv hd hDs hs ht hξ hDst
  rw [hT, hA, hw, ContinuousLinearMap.comp_apply, PathSobolev.boundaryValueOperator_apply, hv, hd]
  -- Both sides are now classes on the segment; compare them pointwise in `t`.
  set a := sliceLpₗᵢ ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x) s
  set b := sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s
  set c := sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add a (J.compLpL 2 μ₁ (b - Lp.operatorMultiplication 2 (S s) c)),
    J.coeFn_compLpL (p := 2) (μ := μ₁) (b - Lp.operatorMultiplication 2 (S s) c),
    Lp.coeFn_sub b (Lp.operatorMultiplication 2 (S s) c), Lp.operatorMultiplication_ae (S s) c,
    hDs, hs, ht, hξ, hDst] with t h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₀, Pi.add_apply, h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆, h₇, h₈]

/-- *Slicing conjugates the strip operator to the trajectory operator.* For the realization $`D` of
$`\partial s + J (\partial t - S(s, t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)`, with
essentially bounded coefficient field {lean}`M`, and the trajectory operator
$`T : u \mapsto (\iota \circ u)' + A(s) u` of the boundary value operators
$`A(s) = J \left(\frac{d}{dt} - S(s)\right)`,
$`\operatorname{sliceLpEquiv} \circ D = T \circ \operatorname{sliceH1L}`: the pointwise intertwining
{name}`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq` as an identity of bounded
operators. -/
theorem sliceLpEquiv_comp_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    (sliceLpEquiv (E := X) (p := 2)
        ENNReal.ofNat_ne_top).toLinearIsometry.toContinuousLinearMap.comp
        ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).comp
        (sliceH1L F₀ F₁) := by
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
  filter_upwards [familyDomainTrajectoryOperator_sliceH1L_ae_eq hMb hM hAL x] with s hs
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, coeFn_sliceLpEquiv, Submodule.subtypeL_apply, hs]

/-- *The kernel of the strip operator is the preimage of the kernel of the trajectory operator.* A
section $`x \in W^{1,2}_F(\mathbb{R} \times [0, 1], X)` solves
$`\partial s \xi + J (\partial t \xi - S(s, t) \xi) = 0` exactly when the path of its slices solves
the trajectory equation $`(\iota \circ u)' + A(s) u = 0` of the boundary value operators
$`A(s) = J \left(\frac{d}{dt} - S(s)\right)`. -/
theorem ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).ker.comap (sliceH1L F₀ F₁ : H1 F₀ F₁ →ₗ[ℝ] _) := by
  ext x
  have h := congrArg (fun f ↦ f x) (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe, ← h,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_eq_zero_iff]

/-- *Slicing preserves the norm of the strip operator.* For the realization $`D` of
$`\partial s + J (\partial t - S(s, t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` and the
trajectory operator $`T` of $`A(s) = J \left(\frac{d}{dt} - S(s)\right)`,
$`\|D x\| = \|T(\operatorname{sliceH1L}(x))\|`, since {name}`sliceLpEquiv` is an isometry. -/
theorem norm_jetOperator_comp_subtypeL_eq (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    (x : H1 F₀ F₁) :
    ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ =
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL
        (sliceH1L F₀ F₁ x)‖ := by
  have h := congrArg (fun f ↦ ‖f x‖) (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map] using h

/-- *A bound from below for the trajectory operator bounds the strip operator from below.* If the
trajectory operator $`T` of $`A(s) = J \left(\frac{d}{dt} - S(s)\right)` satisfies
$`\|u\| \le C \|T u\|`, then the realization $`D` of $`\partial s + J (\partial t - S(s, t))` on
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` satisfies $`\|x\| \le 2 C \|D x\|`. -/
theorem norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    {C : ℝ} (hC : ∀ u, ‖u‖ ≤ C *
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL u‖)
    (x : H1 F₀ F₁) :
    ‖x‖ ≤ 2 * C * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ := by
  rw [norm_jetOperator_comp_subtypeL_eq hMb hM hAL]
  linarith [norm_le_two_mul_norm_sliceH1L x, hC (sliceH1L F₀ F₁ x)]

/-- *A compact-error estimate passes from the trajectory operator to the strip operator.* If the
trajectory operator $`T` of $`A(s) = J \left(\frac{d}{dt} - S(s)\right)` satisfies
$`\|u\| \le C \|T u\| + \|K u\|` with {lean}`K` compact, then the realization $`D` of
$`\partial s + J (\partial t - S(s, t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` satisfies an
estimate $`\|x\| \le C' \|D x\| + \|K' x\|` with $`K'` compact, namely with $`C' = 2 C` and
$`K' x = 2 K(\operatorname{sliceH1L}(x))`. -/
theorem exists_compact_estimate_jetOperator_comp_subtypeL {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    {C : ℝ} {K : WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) →L[ℝ] G}
    (hK : IsCompactOperator K)
    (hbound : ∀ u, ‖u‖ ≤ C *
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL u‖ +
        ‖K u‖) :
    ∃ (C' : ℝ) (K' : H1 F₀ F₁ →L[ℝ] G), IsCompactOperator K' ∧
      ∀ x, ‖x‖ ≤ C' * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ + ‖K' x‖ := by
  refine ⟨2 * C, (2 : ℝ) • K.comp (sliceH1L F₀ F₁), (hK.comp_clm (sliceH1L F₀ F₁)).smul (2 : ℝ),
    fun x ↦ ?_⟩
  rw [norm_jetOperator_comp_subtypeL_eq hMb hM hAL, smul_apply, ContinuousLinearMap.comp_apply,
    norm_smul, Real.norm_two]
  linarith [norm_le_two_mul_norm_sliceH1L x, hbound (sliceH1L F₀ F₁ x)]

/-- *A finite-dimensional kernel passes from the trajectory operator to the strip operator.* If the
trajectory operator of $`A(s) = J \left(\frac{d}{dt} - S(s)\right)` has finite-dimensional kernel
and closed range, the realization of $`\partial s + J (\partial t - S(s, t))` on
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` has finite-dimensional kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    [FiniteDimensional ℝ
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).ker]
    (hT : IsClosed
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).range :
        Set (Lp (Lp X 2 μ₁) 2 μ₀))) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker := by
  obtain ⟨C, P, hP, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hT
  obtain ⟨C', K', hK', hbound'⟩ :=
    exists_compact_estimate_jetOperator_comp_subtypeL hMb hM hAL hP hbound
  exact ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate _ hK' hbound'

/-- *Closed range passes from the trajectory operator to the strip operator.* If the trajectory
operator of $`A(s) = J \left(\frac{d}{dt} - S(s)\right)` has finite-dimensional kernel and closed
range, the realization of $`\partial s + J (\partial t - S(s, t))` on
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` has closed range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    [FiniteDimensional ℝ
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).ker]
    (hT : IsClosed
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).range :
        Set (Lp (Lp X 2 μ₁) 2 μ₀))) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).range :
      Set (Lp X 2 stripMeasure)) := by
  obtain ⟨C, P, hP, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hT
  obtain ⟨C', K', hK', hbound'⟩ :=
    exists_compact_estimate_jetOperator_comp_subtypeL hMb hM hAL hP hbound
  exact ContinuousLinearMap.isClosed_range_of_compact_estimate _ hK' hbound'

/-- *Slicing as an isomorphism of Banach spaces.* When slicing is onto, it is an isomorphism
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X) \simeq L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2((0, 1], X))`,
sending a section to the path of its slices ({name}`TauCeti.StripSobolev.sliceH1L`). Slicing is onto
at Lagrangian boundary conditions
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice")}`TauCeti.StripSobolev.surjective_sliceH1L`).
-/
def sliceH1Equiv (hsurj : Function.Surjective (sliceH1L F₀ F₁)) :
    H1 F₀ F₁ ≃L[ℝ] WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) :=
  ContinuousLinearEquiv.ofBijective (sliceH1L F₀ F₁) (LinearMap.ker_eq_bot.2 injective_sliceH1L)
    (LinearMap.range_eq_top.2 hsurj)

/-- The isomorphism {name}`TauCeti.StripSobolev.sliceH1Equiv` is the slicing map
{name}`TauCeti.StripSobolev.sliceH1L`. -/
@[simp]
theorem coe_sliceH1Equiv (hsurj : Function.Surjective (sliceH1L F₀ F₁)) :
    (sliceH1Equiv hsurj : H1 F₀ F₁ →L[ℝ]
      WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀)) = sliceH1L F₀ F₁ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- The isomorphism {name}`TauCeti.StripSobolev.sliceH1Equiv` sends a section to the path of its
slices. -/
theorem sliceH1Equiv_apply (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (x : H1 F₀ F₁) :
    sliceH1Equiv hsurj x = sliceH1L F₀ F₁ x :=
  DFunLike.congr_fun (coe_sliceH1Equiv hsurj) x

/-- *The strip operator and the trajectory operator are Fredholm together.* If slicing
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X) \to L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2((0, 1], X))`
is onto, then, under the hypotheses of
{name}`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`, the realization of
$`\partial s + J (\partial t - S(s, t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` is Fredholm
exactly when the trajectory operator $`u \mapsto (\iota \circ u)' + J (d/dt - S(s)) u` is. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (sliceH1Equiv hsurj)
    (sliceLpEquiv (E := X) (p := 2) ENNReal.ofNat_ne_top).toContinuousLinearEquiv
    (by
      rw [coe_sliceH1Equiv]
      exact sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

/-- *The strip operator and the trajectory operator have the same index.* If slicing is onto, then,
under the hypotheses of {name}`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`,
the realization of $`\partial s + J (\partial t - S(s, t))` on
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` and the trajectory operator
$`u \mapsto (\iota \circ u)' + J (d/dt - S(s)) u` have the same index. -/
theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).index := by
  -- Conjugate by slicing on the target and on the domain, which leaves the index unchanged.
  rw [← ContinuousLinearMap.index_equiv_comp
      ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL)
      (sliceLpEquiv (E := X) (p := 2) ENNReal.ofNat_ne_top).toContinuousLinearEquiv,
    ← ContinuousLinearMap.index_comp_equiv
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL)
      (sliceH1Equiv hsurj), coe_sliceH1Equiv]
  exact congrArg ContinuousLinearMap.index (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

end Banach

/-! ### Strips between nondegenerate chords -/

section Chord

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F₀ F₁ : Submodule ℝ X} {J : X →L[ℝ] X} {M : ℝ × ℝ → X × X × X →L[ℝ] X}

/-- *The strip operator between nondegenerate chords has finite-dimensional kernel.* Let {lean}`J`
be invertible and skew-adjoint, let {lean}`F₀` and {lean}`F₁` be isotropic for
$`\langle J \cdot, \cdot \rangle`, and let $`S(s)` be a continuous path of coefficients converging
to {lean}`J`-symmetric coefficients $`S_-` and $`S_+` at $`\mp\infty` whose boundary value problems
are uniquely solvable. Then the realization of $`\partial s + J (\partial t - S(s, t))` on
$`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` has a finite-dimensional kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} (hS : Continuous S) {Sbot Stop : Lp (X →L[ℝ] X) ∞ μ₁}
    (hbot : Tendsto S atBot (nhds Sbot)) (htop : Tendsto S atTop (nhds Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator F₀ F₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator F₀ F₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker := by
  obtain ⟨AL, hAL⟩ := PathSobolev.exists_ae_eq_compLpL_comp_boundaryValueOperator (F₀ := F₀)
    (F₁ := F₁) J hS hbot htop
  have hT := PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hS hbot
    htop hSymmbot hSymmtop hBbot hBtop hAL
  have := hT.finite_ker
  exact finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range hMb hM hAL
    hT.isClosed_range

/-- *The strip operator between nondegenerate chords has closed range.* Under the hypotheses of
{name}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible`, the
realization of $`\partial s + J (\partial t - S(s, t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)`
has closed range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} (hS : Continuous S) {Sbot Stop : Lp (X →L[ℝ] X) ∞ μ₁}
    (hbot : Tendsto S atBot (nhds Sbot)) (htop : Tendsto S atTop (nhds Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator F₀ F₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator F₀ F₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).range :
      Set (Lp X 2 stripMeasure)) := by
  obtain ⟨AL, hAL⟩ := PathSobolev.exists_ae_eq_compLpL_comp_boundaryValueOperator (F₀ := F₀)
    (F₁ := F₁) J hS hbot htop
  have hT := PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hS hbot
    htop hSymmbot hSymmtop hBbot hBtop hAL
  have := hT.finite_ker
  exact isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range hMb hM hAL hT.isClosed_range

/-- *The stationary strip operator over a nondegenerate chord is bounded below.* Let {lean}`J` be
invertible and skew-adjoint, let {lean}`F₀` and {lean}`F₁` be isotropic for
$`\langle J \cdot, \cdot \rangle`, and let {lean}`S₀` be a {lean}`J`-symmetric coefficient whose
boundary value problem is uniquely solvable. Then the realization $`D` of
$`\partial s + J (\partial t - S_0(t))` on $`W^{1,2}_F(\mathbb{R} \times [0, 1], X)` satisfies
$`\|x\| \le C \|D x\|` for some $`C`. -/
theorem exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_isInvertible [CompleteSpace X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S₀ : Lp (X →L[ℝ] X) ∞ μ₁} (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪S₀ t u, J v⟫ = ⟪J u, S₀ t v⟫)
    (hB : (PathSobolev.boundaryValueOperator F₀ F₁ S₀).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S₀ t v.1)) :
    ∃ C, ∀ x, ‖x‖ ≤ C * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ := by
  set A₀ := (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ S₀)
  obtain ⟨e, he⟩ :=
    PathSobolev.isInvertible_domainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hSymm hB
  have hAL := (memLp_top_const (μ := μ₀) A₀).coeFn_toLp
  have hT := WeakDerivStep.familyDomainTrajectoryOperator_of_ae_eq_const (p := 2)
    (PathSobolev.valueL F₀ F₁) hAL
  refine ⟨2 * ‖e.symm.toContinuousLinearMap‖,
    norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL (S := fun _ ↦ S₀) hMb hM hAL fun u ↦ ?_⟩
  rw [hT, ← he]
  calc ‖u‖ = ‖e.symm.toContinuousLinearMap (e u)‖ := by simp
    _ ≤ _ := e.symm.toContinuousLinearMap.le_opNorm _

end Chord

end TauCeti.StripSobolev
