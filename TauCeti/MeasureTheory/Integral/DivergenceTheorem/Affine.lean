/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box
public import TauCeti.Topology.Algebra.Module.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence theorem on affine parallelepipeds

Let $`L` be a real continuous linear automorphism of $`\iota \to \mathbb{R}`, let
$`p : \iota \to \mathbb{R}` and write $`A(u) = p + L(u)`, so that $`A` maps the unit cube
$`[0, 1]^{\iota}` onto a parallelepiped. A flux field $`F : \iota \to (\iota \to \mathbb{R}) \to E`
(component $`i` of the field is $`F(i)`) is transported to the unit cube by the _cofactor pullback_

$`H(j, u) = \det L \cdot \sum_{i} (L^{-1})_{ji} \cdot F(i, A(u))`,

where $`(L^{-1})_{ji} = L^{-1}(\operatorname{Pi.single}(i, 1))(j)` is the $`(j, i)` entry of the
matrix of $`L^{-1}`. The matrix $`\det L \cdot L^{-1}` is the adjugate of $`L`. The field $`H` is
the contravariant Piola transform of $`F` along $`A`: it is the coordinate expression of the
pullback along $`A` of the flux form $`\sum_{i} (-1)^i F(i) \, dx_0 \wedge \cdots \wedge dx_n`
(with $`dx_i` omitted from the $`i`-th product). Its divergence is the signed determinant times the
divergence of $`F`:

$`\sum_{j} \partial_j H(j, u) = \det L \cdot \sum_{i} \partial_i F(i, A(u))`,

whenever every $`F(i)` is differentiable at $`A(u)`, because the coefficient of $`\partial_k F(i)`
is $`\det L \cdot \sum_{j} (L^{-1})_{ji} L_{kj} = \det L \cdot \delta_{ki}`
({name}`ContinuousLinearEquiv.sum_cofactor_comp_apply_single`). Unlike the absolute value in the
change of variables formula, the determinant here is signed.

Applying Mathlib's divergence theorem on the unit cube,
{name}`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`, to $`H` gives the
divergence theorem on the parallelepiped $`A '' [0, 1]^{\iota}`, with the boundary flux
{forward}`ContinuousLinearEquiv.affineFluxBoundary` of $`L`, $`p` and $`F`, which equals
{name}`TauCeti.boxBoundarySum` with bounds $`0` and $`1` applied to $`H` over the faces of the unit
cube on one side. When $`L` is the positive diagonal scaling $`\operatorname{diag}(b - a)` from $`a`
to $`b` ($`a < b` coordinatewise), {name}`ContinuousLinearEquiv.affineFluxBoundary` of $`L`, $`a`
and $`F` recovers {name}`TauCeti.boxBoundarySum` applied to $`a`, $`b` and $`F` unconditionally.

## Main declarations

* {forward}`ContinuousLinearEquiv.affineFluxPullback`: the cofactor pullback $`H` of a flux field.
* {forward}`ContinuousLinearEquiv.hasFDerivAt_affineFluxPullback`: the derivative of $`H(j)` at
  $`u`.
* {forward}`ContinuousLinearEquiv.sum_fderiv_affineFluxPullback`: the divergence of $`H` at $`u` is
  $`\det L` times the divergence of $`F` at $`A(u)`.
* {forward}`ContinuousLinearEquiv.affineFluxBoundary`: the signed cofactor boundary flux on
  $`[0, 1]^{n+1}`.
* {forward}`ContinuousLinearEquiv.integral_divergence_eq_affineFluxBoundary`: *the divergence
  theorem on an affine parallelepiped*, in cofactor form on the unit cube.
* {forward}`ContinuousLinearEquiv.affineFluxBoundary_piCongrRight_smulLeft`: positive diagonal
  scaling from $`a` by $`b - a` identifies
  {forward (full := ContinuousLinearEquiv.affineFluxBoundary)}`affineFluxBoundary` with
  {name}`TauCeti.boxBoundarySum` applied to $`a`, $`b` and $`F`.

## References

* P. G. Ciarlet, _Mathematical Elasticity, Vol. I: Three-Dimensional Elasticity_, North-Holland
  (1988), §1.7, for the Piola transform and the Piola identity, of which the cofactor pullback
  and its divergence formula are the affine case.
-/

public section

open MeasureTheory Set

namespace ContinuousLinearEquiv

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cofactor pullback of a flux field {lean}`F` along the affine map $`u \mapsto p + L u`:
$`H(j, u) = \det L \cdot \sum_{i} (L^{-1})_{ji} \cdot F(i, p + L(u))`, where
$`(L^{-1})_{ji} = L^{-1}(\operatorname{Pi.single}(i, 1))(j)`. When every $`F(i)` is differentiable
at {lean}`p + L u`, its divergence at {lean}`u` is $`\det L` times the divergence of {lean}`F` at
{lean}`p + L u` ({forward}`ContinuousLinearEquiv.sum_fderiv_affineFluxPullback`). -/
noncomputable def affineFluxPullback (L : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (p : ι → ℝ)
    (F : ι → (ι → ℝ) → E) (j : ι) (u : ι → ℝ) : E :=
  LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) • ∑ i, L.symm (Pi.single i 1) j • F i (p + L u)

variable (L : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (p : ι → ℝ) (F : ι → (ι → ℝ) → E)

theorem affineFluxPullback_apply (j : ι) (u : ι → ℝ) :
    L.affineFluxPullback p F j u =
      LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) • ∑ i, L.symm (Pi.single i 1) j • F i (p + L u) := by
  rw [affineFluxPullback]

/-- For $`L` the identity the cofactor pullback is the translated field $`u \mapsto F j (p + u)`. -/
@[simp]
theorem affineFluxPullback_refl (j : ι) (u : ι → ℝ) :
    (ContinuousLinearEquiv.refl ℝ (ι → ℝ)).affineFluxPullback p F j u = F j (p + u) := by
  have hid : (ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = LinearMap.id := by
    ext; simp
  simp [affineFluxPullback_apply, Pi.single_apply, hid]

/-- The cofactor pullback of the zero field family vanishes. -/
@[simp]
theorem affineFluxPullback_zero :
    L.affineFluxPullback p (0 : ι → (ι → ℝ) → E) = 0 := by
  ext j u
  simp [affineFluxPullback_apply]

/-- Pointwise-lambda form of {name}`affineFluxPullback_zero`, retained as a separate {attr}`@[simp]`
rule so {tactic}`simp` rewrites {lean}`fun _ _ ↦ 0` as well as $`0` (as in
{name}`MeasureTheory.integral_zero'` and
{name (scope := "Mathlib.Data.Matrix.Mul")}`Matrix.dotProduct_zero'`). -/
@[simp]
theorem affineFluxPullback_zero' :
    L.affineFluxPullback p (fun _ _ ↦ (0 : E)) = 0 :=
  L.affineFluxPullback_zero p

theorem affineFluxPullback_smul (r : ℝ) :
    L.affineFluxPullback p (fun i x ↦ r • F i x) = fun j u ↦ r • L.affineFluxPullback p F j u := by
  ext j u
  simp only [affineFluxPullback_apply, smul_comm _ r, Finset.smul_sum]

theorem affineFluxPullback_neg :
    L.affineFluxPullback p (fun i x ↦ -F i x) = fun j u ↦ -L.affineFluxPullback p F j u := by
  ext j u
  simpa using congr_fun₂ (L.affineFluxPullback_smul p F (-1 : ℝ)) j u

theorem affineFluxPullback_add (G : ι → (ι → ℝ) → E) :
    L.affineFluxPullback p (fun i x ↦ F i x + G i x) =
      fun j u ↦ L.affineFluxPullback p F j u + L.affineFluxPullback p G j u := by
  ext j u
  simp [affineFluxPullback_apply, smul_add, Finset.sum_add_distrib]

/-- For an invertible diagonal scaling $`L = \operatorname{diag}(d)` ($`d : \iota \to \mathbb{R}^x`)
from base point {lean}`p`, the {lean}`j`-th component of
{lean}`affineFluxPullback (piCongrRight fun i ↦ (smulLeft (d i) : ℝ ≃L[ℝ] ℝ)) p F` scales
{lean}`F j` by the signed cofactor product {lean}`∏ i ∈ Finset.univ.erase j, (d i : ℝ)`. -/
theorem affineFluxPullback_piCongrRight_smulLeft (d : ι → ℝˣ) (p : ι → ℝ)
    (F : ι → (ι → ℝ) → E) (j : ι) (u : ι → ℝ) :
    affineFluxPullback (piCongrRight fun i ↦ (smulLeft (d i) : ℝ ≃L[ℝ] ℝ)) p F j u =
      (∏ i ∈ Finset.univ.erase j, (d i : ℝ)) • F j (fun i ↦ p i + d i * u i) := by
  set e : ι → ℝ ≃L[ℝ] ℝ := fun i ↦ smulLeft (d i)
  have hdet : LinearMap.det (piCongrRight e : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = ∏ i, (d i : ℝ) := by
    simp [e, det_piCongrRight, Units.smul_def]
  have hsymm : (e j).symm 1 = ((d j : ℝ))⁻¹ := by
    apply mul_left_cancel₀ (d j).ne_zero
    have happ : e j ((e j).symm 1) = 1 := apply_symm_apply (e j) 1
    simp only [e, smulLeft_apply_apply, Units.smul_def, smul_eq_mul] at happ
    rw [happ, mul_inv_cancel₀ (d j).ne_zero]
  have hsum : ∑ i, (piCongrRight e).symm (Pi.single i 1) j • F i (p + piCongrRight e u) =
      ((d j : ℝ))⁻¹ • F j (fun i ↦ p i + d i * u i) := by
    rw [Finset.sum_eq_single j]
    · have hfun : p + piCongrRight e u = fun i ↦ p i + d i * u i := by
        ext i
        simp [e, Units.smul_def]
      simp [hsymm, hfun]
    · intro _ _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [affineFluxPullback_apply, hdet, hsum, smul_smul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    mul_right_comm, mul_inv_cancel₀ (d j).ne_zero, one_mul]

/-- The cofactor pullback of a field continuous on the parallelepiped $`A '' s` is continuous on
{lean}`s`, where $`A(u) = p + L(u)`. -/
theorem continuousOn_affineFluxPullback {s : Set (ι → ℝ)}
    (hF : ∀ i, ContinuousOn (F i) ((fun u ↦ p + L u) '' s)) (j : ι) :
    ContinuousOn (L.affineFluxPullback p F j) s := by
  have hA : ContinuousOn (fun u ↦ p + L u) s := (continuous_const.add L.continuous).continuousOn
  refine continuousOn_const.smul (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.smul ?_)
  exact (hF i).comp hA (mapsTo_image _ s)

/-- The derivative of a component of the cofactor pullback: if each $`F(i)` has derivative $`F'(i)`
at {lean}`p + L u`, then $`H(j)` has derivative
$`\det L \cdot \sum_{i} (L^{-1})_{ji} \cdot (F'(i) \circ L)` at {lean}`u`. -/
theorem hasFDerivAt_affineFluxPullback {F' : ι → (ι → ℝ) →L[ℝ] E} {u : ι → ℝ}
    (hF : ∀ i, HasFDerivAt (F i) (F' i) (p + L u)) (j : ι) :
    HasFDerivAt (L.affineFluxPullback p F j)
      (LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) •
        ∑ i, L.symm (Pi.single i 1) j • (F' i).comp (L : (ι → ℝ) →L[ℝ] ι → ℝ)) u := by
  have hA : HasFDerivAt (fun u ↦ p + L u) (L : (ι → ℝ) →L[ℝ] ι → ℝ) u :=
    (L : (ι → ℝ) →L[ℝ] ι → ℝ).hasFDerivAt.const_add p
  unfold affineFluxPullback
  exact (HasFDerivAt.fun_sum fun i _ ↦
    ((hF i).comp u hA).const_smul (L.symm (Pi.single i 1) j)).const_smul
      (LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ))

/-- *The divergence of the cofactor pullback.* If every component of the field {lean}`F` is
differentiable at {lean}`p + L u`, then the divergence of the cofactor pullback at {lean}`u` is
$`\det L` times the divergence of {lean}`F` at {lean}`p + L u`. -/
theorem sum_fderiv_affineFluxPullback {u : ι → ℝ}
    (hF : ∀ i, DifferentiableAt ℝ (F i) (p + L u)) :
    ∑ j, fderiv ℝ (L.affineFluxPullback p F j) u (Pi.single j 1) =
      LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) •
        ∑ i, fderiv ℝ (F i) (p + L u) (Pi.single i 1) := by
  have h j := (L.hasFDerivAt_affineFluxPullback p F (fun i ↦ (hF i).hasFDerivAt) j).fderiv
  simp_rw [h]
  exact L.sum_cofactor_comp_apply_single _

section Boundary

variable {n : ℕ} (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
  (F : Fin (n + 1) → (Fin (n + 1) → ℝ) → E)

/-- The signed cofactor boundary flux of {lean}`F` on the affine parallelepiped
$`u \mapsto p + L u`: the unit- cube {name}`TauCeti.boxBoundarySum` of the cofactor pullback
{lean}`L.affineFluxPullback p F`. -/
noncomputable def affineFluxBoundary : E :=
  TauCeti.boxBoundarySum 0 1 (L.affineFluxPullback p F)

theorem affineFluxBoundary_def :
    L.affineFluxBoundary p F = TauCeti.boxBoundarySum 0 1 (L.affineFluxPullback p F) :=
  (rfl)

theorem affineFluxBoundary_eq_sum :
    L.affineFluxBoundary p F =
      ∑ j, ((∫ x in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 1 x)) -
        ∫ x in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 0 x)) :=
  TauCeti.boxBoundarySum_zero_one _

/-- The cofactor boundary flux of the zero field family vanishes. For the pointwise lambda form
{lean}`fun _ _ ↦ 0`, see {forward}`affineFluxBoundary_const`. -/
@[simp]
theorem affineFluxBoundary_zero :
    L.affineFluxBoundary p (0 : Fin (n + 1) → (Fin (n + 1) → ℝ) → E) = 0 := by
  simp [affineFluxBoundary_def]

/-- Constant field families have zero cofactor boundary flux, for either sign of $`\det L`. -/
@[simp]
theorem affineFluxBoundary_const (c : Fin (n + 1) → E) :
    L.affineFluxBoundary p (fun i _ ↦ c i) = 0 := by
  have h : L.affineFluxPullback p (fun i _ ↦ c i) = fun j _ ↦
      LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) •
        ∑ i, L.symm (Pi.single i 1) j • c i := by
    ext j u
    rw [affineFluxPullback_apply]
  rw [affineFluxBoundary_def, h]
  exact TauCeti.boxBoundarySum_const 0 1 _

/-- On the identity chart at the origin, {name}`affineFluxBoundary` is
{name}`TauCeti.boxBoundarySum` with bounds $`0` and $`1`.
-/
@[simp]
theorem affineFluxBoundary_refl_zero :
    (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).affineFluxBoundary 0 F =
      TauCeti.boxBoundarySum 0 1 F := by
  have h : (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).affineFluxPullback 0 F = F := by
    ext j u
    simp
  rw [affineFluxBoundary_def, h]

theorem affineFluxBoundary_smul (r : ℝ) :
    L.affineFluxBoundary p (fun i x ↦ r • F i x) = r • L.affineFluxBoundary p F := by
  rw [affineFluxBoundary_def, affineFluxPullback_smul, TauCeti.boxBoundarySum_smul,
    ← affineFluxBoundary_def]

theorem affineFluxBoundary_neg :
    L.affineFluxBoundary p (fun i x ↦ -F i x) = -L.affineFluxBoundary p F := by
  simpa using L.affineFluxBoundary_smul p F (-1 : ℝ)

/-- Additivity of {name}`affineFluxBoundary` for fields continuous on the closed parallelepiped. -/
theorem affineFluxBoundary_add_of_continuousOn {G : Fin (n + 1) → (Fin (n + 1) → ℝ) → E}
    (hF : ∀ i, ContinuousOn (F i) ((fun u ↦ p + L u) '' Icc 0 1))
    (hG : ∀ i, ContinuousOn (G i) ((fun u ↦ p + L u) '' Icc 0 1)) :
    L.affineFluxBoundary p (fun i x ↦ F i x + G i x) =
      L.affineFluxBoundary p F + L.affineFluxBoundary p G := by
  rw [affineFluxBoundary_def, affineFluxPullback_add]
  exact TauCeti.boxBoundarySum_add_of_continuousOn zero_le_one
    (L.continuousOn_affineFluxPullback p F hF) (L.continuousOn_affineFluxPullback p G hG)

/-- *The divergence theorem on an affine parallelepiped.* Let $`A(u) = p + L(u)` and let {lean}`F`
be a flux field continuous on the parallelepiped $`A '' [0, 1]^{n+1}`, differentiable with
derivatives $`F'(i)` at $`A(u)` for every interior point $`u` of the unit cube off a countable set,
and with $`u \mapsto \operatorname{div}(F)(A(u))` integrable on the unit cube. Then $`\det L` times
the integral of $`\operatorname{div}(F) \circ A` over the unit cube equals the signed cofactor
boundary flux {lean}`L.affineFluxBoundary p F`. -/
theorem integral_divergence_eq_affineFluxBoundary
    (F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] E)
    (s : Set (Fin (n + 1) → ℝ)) (hs : s.Countable)
    (Hc : ∀ i, ContinuousOn (F i) ((fun u ↦ p + L u) '' Icc 0 1))
    (Hd : ∀ u ∈ (univ.pi fun _ ↦ Ioo 0 1) \ s, ∀ i,
      HasFDerivAt (F i) (F' i (p + L u)) (p + L u))
    (Hi : IntegrableOn (fun u ↦ ∑ i, F' i (p + L u) (Pi.single i 1)) (Icc 0 1)) :
    LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) •
        ∫ u in Icc 0 1, ∑ i, F' i (p + L u) (Pi.single i 1) =
      L.affineFluxBoundary p F := by
  -- The explicit derivative of the cofactor pullback, defined at every point of the cube.
  let H' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] E := fun j u ↦
    LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) •
      ∑ i, L.symm (Pi.single i 1) j •
        (F' i (p + L u)).comp (L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ)
  have hdiv : ∀ u, ∑ j, H' j u (Pi.single j 1) =
      LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) •
        ∑ i, F' i (p + L u) (Pi.single i 1) :=
    fun u ↦ L.sum_cofactor_comp_apply_single fun i ↦ F' i (p + L u)
  have h := integral_divergence_of_hasFDerivAt_off_countable' 0 1 zero_le_one
    (L.affineFluxPullback p F) H' s hs (L.continuousOn_affineFluxPullback p F Hc)
    (fun u hu j ↦ L.hasFDerivAt_affineFluxPullback p F (Hd u hu) j)
    (by simp only [hdiv]; exact Hi.smul _)
  rw [affineFluxBoundary_eq_sum]
  simpa only [hdiv, integral_smul, Pi.zero_comp, Pi.one_comp, Pi.zero_apply, Pi.one_apply]
    using h

/-- A continuous field on the closed parallelepiped with pointwise interior derivatives of zero
divergence has vanishing signed cofactor boundary flux, for either orientation of {lean}`L`. -/
theorem affineFluxBoundary_eq_zero_of_hasFDerivAt
    {F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] E}
    (Hc : ∀ i, ContinuousOn (F i) ((fun u ↦ p + L u) '' Icc 0 1))
    (Hd : ∀ u ∈ univ.pi fun _ ↦ Ioo 0 1, ∀ i,
      HasFDerivAt (F i) (F' i (p + L u)) (p + L u))
    (Hzero : ∀ u ∈ univ.pi fun _ ↦ Ioo 0 1, ∑ i, F' i (p + L u) (Pi.single i 1) = 0) :
    L.affineFluxBoundary p F = 0 := by
  rw [affineFluxBoundary_def]
  exact TauCeti.boxBoundarySum_eq_zero_of_hasFDerivAt zero_le_one
    (L.continuousOn_affineFluxPullback p F Hc)
    (fun u hu j ↦ L.hasFDerivAt_affineFluxPullback p F (Hd u (by simpa using hu)) j) fun u hu ↦ by
      rw [L.sum_cofactor_comp_apply_single, Hzero u (by simpa using hu), smul_zero]

end Boundary

section Diagonal

variable {n : ℕ}

/-- Positive diagonal scaling $`L = \operatorname{diag}(b - a)` from {lean}`a` ($`a < b`
coordinatewise) identifies the cofactor boundary flux
{name}`ContinuousLinearEquiv.affineFluxBoundary` of $`L`, $`a` and $`F` with
{lean}`TauCeti.boxBoundarySum a b F`, without continuity, measurability or completeness hypotheses.
-/
theorem affineFluxBoundary_piCongrRight_smulLeft {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (F : Fin (n + 1) → (Fin (n + 1) → ℝ) → E) :
    affineFluxBoundary (piCongrRight fun i ↦
        (smulLeft (Units.mk0 (b i - a i) (sub_ne_zero.mpr (hab i).ne')) : ℝ ≃L[ℝ] ℝ))
      a F = TauCeti.boxBoundarySum a b F := by
  rw [affineFluxBoundary_def,
    TauCeti.boxBoundarySum_eq_boxBoundarySum_zero_one fun i ↦ (hab i).le]
  congr 1
  ext j u
  have hprod : ∏ i ∈ Finset.univ.erase j, (b i - a i) =
      ∏ r : Fin n, (b (j.succAbove r) - a (j.succAbove r)) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hab j).ne')
    rw [Finset.mul_prod_erase Finset.univ (fun i ↦ b i - a i) (Finset.mem_univ j),
      Fin.prod_univ_succAbove (fun i ↦ b i - a i) j]
  simpa [Units.val_mk0, hprod] using
    affineFluxPullback_piCongrRight_smulLeft
      (fun i ↦ Units.mk0 (b i - a i) (sub_ne_zero.mpr (hab i).ne')) a F j u

end Diagonal

end ContinuousLinearEquiv
