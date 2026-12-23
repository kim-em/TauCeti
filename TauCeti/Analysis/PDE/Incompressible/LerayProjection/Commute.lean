/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.PDE.Incompressible.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray projection commutes with symmetries, convolutions and derivatives

Let $`\mu` be an additive Haar measure on a finite-dimensional real inner product space $`E`. The
Leray projection $`\mathbb{P}` on $`L^2(\mu; E)` ({name}`TauCeti.lerayProjection`) is the orthogonal
projection onto the solenoidal fields $`L^2_{\sigma}`, so it commutes with every linear isometric
equivalence of $`L^2` that maps $`L^2_{\sigma}` onto itself
({forward}`TauCeti.lerayProjection_map_of_mem_solenoidalLp_iff`). Examples are the translations, the
rigid motions $`u \mapsto L \circ u \circ g^{-1}` of vector fields, where $`L` is the linear part of
the affine isometry $`g`, and the dilations.

Commutation with translations alone has two further consequences. Averaging over translates,
$`\mathbb{P}` commutes with convolution by every scalar kernel, in particular with the heat
semigroup: $`\mathbb{P} e^{t\Delta} = e^{t\Delta} \mathbb{P}`. And $`\mathbb{P}` commutes with weak
derivatives: if $`u \in L^2` has weak derivative $`u' \in L^2` in the direction $`v`, then
$`\mathbb{P}u` has weak derivative $`\mathbb{P}u'`. So $`\mathbb{P}` maps $`H^1` fields to $`H^1`
fields, and since it is a contraction of $`L^2`, it does not increase the Dirichlet energy
$`\int \|\nabla u\|^2`.

## Main declarations

* {forward}`TauCeti.lerayProjection_map_of_mem_solenoidalLp_iff`: $`\mathbb{P}` commutes with the
  linear isometric equivalences of $`L^2` that preserve and reflect solenoidality.
* {forward}`TauCeti.lerayProjection_translateLp`, {forward}`TauCeti.lerayProjection_rigidMotionₗᵢ`
  and {forward}`TauCeti.lerayProjection_dilateLp`: commutation with translations, rigid motions and
  dilations.
* {forward}`TauCeti.lerayProjection_convolutionLp` and
  {forward}`TauCeti.lerayProjection_heatSemigroup`: commutation with convolutions and with the heat
  semigroup.
* {forward}`TauCeti.HasWeakLineDerivOn.lerayProjection`: commutation with weak derivatives.
* {forward}`TauCeti.HasWeakFDerivOn.exists_lerayProjection` and
  {forward}`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le`: the
  projection of an $`H^1` field is an $`H^1` field, with no larger Dirichlet energy.

## References

* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, §2.1.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- *The Leray projection commutes with the symmetries of the solenoidal fields:* a linear isometric
equivalence {lean}`T` of $`L^2(\mu; E)` such that $`T(v)` is solenoidal exactly when $`v` is
satisfies $`\mathbb{P}(T(u)) = T(\mathbb{P}(u))`. -/
theorem lerayProjection_map_of_mem_solenoidalLp_iff [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (T : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ)
    (hT : ∀ v, T v ∈ solenoidalLp E 2 μ ↔ v ∈ solenoidalLp E 2 μ) (u : Lp E 2 μ) :
    lerayProjection μ (T u) = T (lerayProjection μ u) := by
  -- By `hT`, `T` maps the solenoidal fields onto themselves.
  have hK : (solenoidalLp E 2 μ).toSubmodule.map (T.toLinearEquiv : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ) =
      (solenoidalLp E 2 μ).toSubmodule := by
    ext v
    rw [Submodule.mem_map_equiv]
    simpa using (hT (T.symm v)).symm
  simpa [lerayProjection_def, hK] using
    Submodule.starProjection_map_apply T (solenoidalLp E 2 μ).toSubmodule (T u)

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Symmetries -/

/-- *The Leray projection commutes with translations.* -/
theorem lerayProjection_translateLp (a : E) (u : Lp E 2 μ) :
    lerayProjection μ (μ.translateLp 2 a u) = μ.translateLp 2 a (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ translateLp_mem_solenoidalLp_iff) u

/-- *The Leray projection commutes with rigid motions.* Let {lean}`g` be an affine isometry of
{lean}`E` with linear part $`L`. The Leray projection of the moved field
$`x \mapsto L(u(g^{-1}(x)))` is the moved field of $`\mathbb{P}u`. For linear {lean}`g` this is the
equivariance of $`\mathbb{P}` under orthogonal changes of variables. -/
theorem lerayProjection_rigidMotionₗᵢ (g : E ≃ᵃⁱ[ℝ] E) (u : Lp E 2 μ) :
    lerayProjection μ (Lp.rigidMotionₗᵢ μ 2 g.linearIsometryEquiv g.symm u) =
      Lp.rigidMotionₗᵢ μ 2 g.linearIsometryEquiv g.symm (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ rigidMotionₗᵢ_mem_solenoidalLp_iff) u

/-- *The Leray projection commutes with dilations.* -/
theorem lerayProjection_dilateLp {r : ℝ} (hr : 0 < r) (u : Lp E 2 μ) :
    lerayProjection μ (μ.dilateLp ℝ 2 r hr u) = μ.dilateLp ℝ 2 r hr (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ dilateLp_mem_solenoidalLp_iff hr) u

/-! ### Convolutions, the heat semigroup and weak derivatives -/

/-- *The Leray projection commutes with convolution by a scalar kernel:*
$`\mathbb{P}(k \star u) = k \star \mathbb{P}u`. The kernel is unrestricted because
{name}`TauCeti.convolutionLp` is zero for a non-integrable kernel. -/
theorem lerayProjection_convolutionLp (k : E → ℝ) (u : Lp E 2 μ) :
    lerayProjection μ (convolutionLp ENNReal.ofNat_ne_top k μ u) =
      convolutionLp ENNReal.ofNat_ne_top k μ (lerayProjection μ u) :=
  (lerayProjection μ).map_convolutionLp lerayProjection_translateLp _ _ k u

/-- *The Leray projection commutes with the heat semigroup:*
$`\mathbb{P} e^{t\Delta} = e^{t\Delta} \mathbb{P}`. -/
theorem lerayProjection_heatSemigroup (t : ℝ≥0) (u : Lp E 2 (volume : Measure E)) :
    lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t u) =
      heatSemigroup ENNReal.ofNat_ne_top t (lerayProjection volume u) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [heatSemigroup_apply _ ht, lerayProjection_convolutionLp]

/-- *The Leray projection commutes with weak derivatives:* if $`u \in L^2` has weak derivative
$`u' \in L^2` in the direction {lean}`v` on the whole space, then $`\mathbb{P}u` has weak derivative
$`\mathbb{P}u'`. -/
theorem HasWeakLineDerivOn.lerayProjection {u u' : Lp E 2 μ} {v : E}
    (h : HasWeakLineDerivOn μ ⊤ u u' v) :
    HasWeakLineDerivOn μ ⊤ (TauCeti.lerayProjection μ u) (TauCeti.lerayProjection μ u') v :=
  h.map_of_translateLp _ lerayProjection_translateLp ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top

/-- *The Leray projection maps $`H^1` to $`H^1`:* if $`u \in L^2` has weak derivative $`D \in L^2`
on the whole space, then $`\mathbb{P}u` has a weak derivative $`D' \in L^2`, with
$`D'(w) = \mathbb{P}(D(w))` for every direction $`w`. Its Hilbert–Schmidt norm is bounded in
{forward}`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le`. -/
theorem HasWeakFDerivOn.exists_lerayProjection {u : Lp E 2 μ} {D : Lp (E →L[ℝ] E) 2 μ}
    (h : HasWeakFDerivOn μ ⊤ u D) :
    ∃ D' : Lp (E →L[ℝ] E) 2 μ, HasWeakFDerivOn μ ⊤ (TauCeti.lerayProjection μ u) D' ∧
      ∀ w, (ContinuousLinearMap.apply ℝ E w).compLpL 2 μ D' =
        TauCeti.lerayProjection μ ((ContinuousLinearMap.apply ℝ E w).compLpL 2 μ D) :=
  h.exists_map_of_translateLp _ lerayProjection_translateLp ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top

/-- *The Leray projection does not increase the gradient energy:* if $`u \in L^2` has weak
derivative $`D \in L^2` on the whole space and {lean}`D'` is the weak derivative of $`\mathbb{P}u`,
then $`\int \|D'\|^2 \le \int \|D\|^2` in the Hilbert–Schmidt norm. -/
theorem HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le {u : Lp E 2 μ}
    {D : Lp (E →L[ℝ] E) 2 μ} {D' : E → E →L[ℝ] E} (h : HasWeakFDerivOn μ ⊤ u D)
    (h' : HasWeakFDerivOn μ ⊤ (TauCeti.lerayProjection μ u) D') :
    ∫ x, (D' x).hilbertSchmidtNorm ^ 2 ∂μ ≤ ∫ x, (D x).hilbertSchmidtNorm ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨V, hV, hVw⟩ := h.exists_lerayProjection
  have hD' : (fun x ↦ (D' x).hilbertSchmidtNorm ^ 2) =ᵐ[μ]
      fun x ↦ (V x).hilbertSchmidtNorm ^ 2 := by
    have hae : D' =ᵐ[μ] V := by simpa using h'.ae_eq hV
    filter_upwards [hae] with x hx
    rw [hx]
  rw [integral_congr_ae hD', Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq V b,
    Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq D b]
  gcongr with i
  rw [hVw]
  exact norm_lerayProjection_apply_le _

end TauCeti
