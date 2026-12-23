/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Symmetric.TwoNonneg
import scripts.DocRoles

set_option doc.verso true

/-!
# The Böhm–Wilking deformation of algebraic curvature tensors

Let $`V` be a finite-dimensional real inner product space of dimension $`n`. Böhm and Wilking deform
curvature tensors by rescaling the scalar and trace-free Ricci summands of the orthogonal splitting
$`r = \operatorname{weyl}(r) + \operatorname{tracelessRicciPart}(r) + \operatorname{scalarPart}(r)`.
For real parameters $`a, b` their linear map is

$`\ell_{a,b}(r) = r + 2 (n - 1) a r_I + (n - 2) b r_{\operatorname{Ric}_0}`,

where $`r_I = \operatorname{scalarPart}(r)` is $`(\operatorname{Scal} / (n (n - 1))) I`, with $`I`
the identity curvature operator, and
$`r_{\operatorname{Ric}_0} = \operatorname{tracelessRicciPart}(r)` is
$`(2 / (n - 2)) \operatorname{Ric}_0 \wedge \operatorname{id}` on bivectors. This is
{forward}`TauCeti.FourTensor.boehmWilkingDeformation` applied to $`a` and $`b`. It fixes the Weyl
part, multiplies the trace-free Ricci part by $`1 + (n - 2) b` and the scalar part by
$`1 + 2 (n - 1) a`. Consequently these deformations commute and compose by multiplying their
eigenfactors, $`\mathcal{l}_{0,0}` is the identity, and $`\mathcal{l}_{a,b}` is invertible, with
inverse again of the form $`\mathcal{l}_{a',b'}`, as soon as both eigenfactors are nonzero. The
deformation is equivariant under linear isometries and preserves the algebraic curvature tensors.

Böhm and Wilking transport a cone $`C` of curvature tensors invariant under the reaction ODE
$`R' = Q(R)` to the cone $`\mathcal{l}_{a,b}(C)` and study the discrepancy
$`\mathcal{l}_{a,b}^{-1} Q(\mathcal{l}_{a,b} R) - Q(R)`; the invertible deformation on all
four-tensors, {forward}`TauCeti.FourTensor.boehmWilkingDeformationEquiv`, and its restriction to the
algebraic curvature tensors, {forward}`TauCeti.FourTensor.algebraicCurvatureBoehmWilkingEquiv`, are
the maps these constructions use.

The first family of cones in their pinching path is $`\mathcal{l}_{a,b}(C_2)`, with $`C_2` the cone
of 2-nonnegative curvature operators and $`2 a = 2 b + (n - 2) b^2`, for
$`0 \le b \le b_* = (\sqrt{2 n (n - 2) + 4} - 2) / (n (n - 2))`. For $`n \ge 4` its endpoint
$`\mathcal{l}_{a,b}(C_2)` at $`b = b_*` lies in the cone of nonnegative curvature operators, where
the later cones of the path live. If $`-\mu < 0` is the smallest eigenvalue of a 2-nonnegative $`R`,
every other eigenvalue is at least $`\mu`, so $`\operatorname{Ric} \ge (n - 3) \mu` and
$`\operatorname{Scal} \ge (n (n - 1) - 4) \mu`; the curvature operator
$`R + 2 b \operatorname{Ric} \wedge \operatorname{id} + 2 (a - b) (\operatorname{Scal} / n) I` of
$`\mathcal{l}_{a,b} R` is then at least $`(-1 + 2 (n - 3) b + 2 (a - b) (n^2 - n - 4) / n) \mu`,
which is nonnegative at $`b = b_*`.

## Main definitions

* {forward}`TauCeti.FourTensor.boehmWilkingDeformation` applied to $`a` and $`b`: the linear map
  $`\mathcal{l}_{a,b}` on {name}`TauCeti.FourTensor` of $`V`.
* {forward}`TauCeti.FourTensor.boehmWilkingDeformationEquiv`: $`\mathcal{l}_{a,b}` as a continuous
  linear automorphism of {name}`TauCeti.FourTensor` of $`V` when $`1 + 2 (n - 1) a \ne 0` and
  $`1 + (n - 2) b \ne 0`.
* {forward}`TauCeti.FourTensor.algebraicCurvatureBoehmWilkingEquiv`: its restriction to
  $`\operatorname{algebraicCurvatureSubmodule}(V)`.

## Main results

* {forward}`TauCeti.FourTensor.boehmWilkingDeformation_eq_weyl_add`: the eigen-decomposition
  $`\mathcal{l}_{a,b}(r) = \operatorname{weyl}(r) + (1 + (n - 2)(b)) \cdot \operatorname{tracelessRicciPart}(r) + (1 + 2 (n - 1) a) \cdot \operatorname{scalarPart}(r)`.
* {forward}`TauCeti.FourTensor.scalar_boehmWilkingDeformation`,
  {forward}`TauCeti.FourTensor.tracelessRicci_boehmWilkingDeformation` and
  {forward}`TauCeti.FourTensor.ricci_boehmWilkingDeformation`: the contractions of
  $`\mathcal{l}_{a,b} r`.
* {forward}`TauCeti.FourTensor.boehmWilkingDeformation_apply_eq_add_kulkarniNomizu`: away from
  dimension two,
  $`\ell_{a,b} r = r + (b \operatorname{Ric}_0 + (a \operatorname{Scal} / n) g) \odot g`.
* {forward}`TauCeti.FourTensor.boehmWilkingDeformation_comp`: the composition law.
* {forward}`TauCeti.FourTensor.curvatureEndomorphism_boehmWilkingDeformation`: the bivector operator
  of $`\mathcal{l}_{a,b} r` is
  $`R + 2 (n - 1) a (\operatorname{Scal} / (n (n - 1))) I + (n - 2) b (2 / (n - 2)) \operatorname{Ric}_0 \wedge \operatorname{id}`.
* {forward}`LinearIsometryEquiv.boehmWilkingDeformation_compContinuousLinearMap`:
  $`O(n)`-equivariance.
* {forward}`TauCeti.FourTensor.boehmWilkingDeformation_mem_nonnegCurvatureOperatorCone`:
  $`\mathcal{l}_{a,b}` maps 2-nonnegative curvature operators to nonnegative ones when
  $`n (1 - 2 (n - 3) b) \le 2 (a - b) (n^2 - n - 4)`, $`0 \le b` and $`b \le a`.
* {forward}`TauCeti.FourTensor.image_boehmWilkingDeformation_subset_nonnegCurvatureOperatorCone`:
  for $`n \ge 4`, on the curve $`2 a = 2 b + (n - 2) b^2` with $`n (n - 2) b^2 + 4 b \ge 2`, that is
  $`b \ge b_*`, the deformed cone $`\mathcal{l}_{a,b}(C_2)` lies in the cone of nonnegative
  curvature operators.

## References

* C. Böhm and B. Wilking, _Manifolds with positive curvature operators are space forms_,
  Ann. of Math. 167 (2008), 1079–1097, Section 2, and Section 3, proof of Corollary 3.3.
-/

public section

noncomputable section

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The deformation map -/

/-- The *Böhm–Wilking deformation*
$`\ell_{a,b}(r) = r + 2 (n - 1) a r_I + (n - 2) b r_{\operatorname{Ric}_0}` of four-tensors on an
$`n`-dimensional real inner product space, where $`r_I = \operatorname{scalarPart}(r)` and
$`r_{\operatorname{Ric}_0} = \operatorname{tracelessRicciPart}(r)`. It fixes the Weyl part and
rescales the scalar and trace-free Ricci parts by $`1 + 2 (n - 1) a` and $`1 + (n - 2) b`. -/
def boehmWilkingDeformation (a b : ℝ) : FourTensor V →ₗ[ℝ] FourTensor V :=
  LinearMap.id + (2 * ((Module.finrank ℝ V : ℝ) - 1) * a) • scalarPart +
    (((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicciPart

/-- Definition of {lean}`boehmWilkingDeformation a b r`. -/
theorem boehmWilkingDeformation_apply (a b : ℝ) (r : FourTensor V) :
    boehmWilkingDeformation a b r =
      r + (2 * ((Module.finrank ℝ V : ℝ) - 1) * a) • scalarPart r +
        (((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicciPart r := (rfl)

/-- *Eigen-decomposition* of the Böhm–Wilking deformation: $`\mathcal{l}_{a,b}` fixes the Weyl part
and multiplies the trace-free Ricci and scalar parts by $`1 + (n - 2) b` and $`1 + 2 (n - 1) a`. -/
theorem boehmWilkingDeformation_eq_weyl_add (a b : ℝ) (r : FourTensor V) :
    boehmWilkingDeformation a b r =
      weyl r + (1 + ((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicciPart r +
        (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) • scalarPart r := by
  rw [boehmWilkingDeformation_apply, weyl_apply]
  module

/-- $`\mathcal{l}_{a,b}` fixes the Weyl part. -/
@[simp] theorem weyl_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    weyl (boehmWilkingDeformation a b r) = weyl r := by
  simp [boehmWilkingDeformation_apply]

/-- $`\mathcal{l}_{a,b}` multiplies the scalar part by $`1 + 2 (n - 1) a`. -/
@[simp] theorem scalarPart_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    scalarPart (boehmWilkingDeformation a b r) =
      (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) • scalarPart r := by
  simp [boehmWilkingDeformation_apply, add_smul]

/-- $`\mathcal{l}_{a,b}` multiplies the trace-free Ricci part by $`1 + (n - 2) b`. -/
@[simp] theorem tracelessRicciPart_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    tracelessRicciPart (boehmWilkingDeformation a b r) =
      (1 + ((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicciPart r := by
  simp [boehmWilkingDeformation_apply, add_smul]

/-- $`\mathcal{l}_{a,b}` multiplies the scalar contraction by $`1 + 2 (n - 1) a`, in every
dimension.
-/
@[simp] theorem scalar_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    scalar (boehmWilkingDeformation a b r) =
      (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) * scalar r := by
  by_cases h1 : Module.finrank ℝ V = 1
  · simp [boehmWilkingDeformation_apply, h1]
  · simp [boehmWilkingDeformation_apply, scalar_scalarPart h1]
    ring

/-- $`\mathcal{l}_{a,b}` multiplies the trace-free Ricci contraction by $`1 + (n - 2) b`, in every
dimension. -/
@[simp] theorem tracelessRicci_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    tracelessRicci (boehmWilkingDeformation a b r) =
      (1 + ((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicci r := by
  by_cases h2 : Module.finrank ℝ V = 2
  · simp [boehmWilkingDeformation_apply, h2]
  · simp [boehmWilkingDeformation_apply, tracelessRicci_tracelessRicciPart h2, add_smul]

/-- The Ricci contraction of $`\mathcal{l}_{a,b} r` is
$`(1 + (n - 2) b) \operatorname{Ric}_0 + (1 + 2 (n - 1) a) (\operatorname{Scal} / n) g`, in every
dimension. -/
theorem ricci_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    ricci (boehmWilkingDeformation a b r) =
      (1 + ((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicci r +
        ((1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) * scalar r / Module.finrank ℝ V) •
          innerₗ V := by
  rw [← tracelessRicci_boehmWilkingDeformation a b r, ← scalar_boehmWilkingDeformation a b r,
    tracelessRicci_apply]
  abel

/-- Away from dimension two, the Böhm–Wilking deformation adds a Kulkarni–Nomizu product with the
inner product:
$`\ell_{a,b}(r) = r + (b \operatorname{Ric}_0 + (a \operatorname{Scal} / n) g) \odot g`. -/
theorem boehmWilkingDeformation_apply_eq_add_kulkarniNomizu (hn : Module.finrank ℝ V ≠ 2)
    (a b : ℝ) (r : FourTensor V) :
    boehmWilkingDeformation a b r = r + kulkarniNomizu (b • tracelessRicci r +
      (a * scalar r / Module.finrank ℝ V) • innerₗ V) (innerₗ V) := by
  rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
  · -- In dimension at most one, both `Ric₀` and the constant-curvature tensor vanish.
    have h1 : Module.finrank ℝ V ≤ 1 := by omega
    have hgg : kulkarniNomizu (innerₗ V) (innerₗ V) = 0 := by
      have h0 := isAlgebraicCurvature_constantCurvature.eq_zero_of_finrank_le_one h1
      rw [constantCurvature_eq_half_smul_kulkarniNomizu] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    simp [boehmWilkingDeformation_apply, scalarPart_apply, tracelessRicciPart_apply,
      constantCurvature_eq_half_smul_kulkarniNomizu, hgg,
      tracelessRicci_eq_zero_of_finrank_le_one r h1]
  have hn0 : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by norm_cast; omega)
  have hn2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  simp only [boehmWilkingDeformation_apply, scalarPart_apply, tracelessRicciPart_apply,
    constantCurvature_eq_half_smul_kulkarniNomizu, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_smul]
  -- Compare the coefficients of `r`, `Ric₀ ⊙ g` and `g ⊙ g`.
  match_scalars <;> field_simp

/-- $`\mathcal{l}_{a,b}` fixes every four-tensor with vanishing Ricci contraction, in particular
every Weyl curvature tensor. -/
theorem boehmWilkingDeformation_apply_of_ricci_eq_zero (a b : ℝ) {r : FourTensor V}
    (hr : ricci r = 0) : boehmWilkingDeformation a b r = r := by
  have hs : scalar r = 0 := by rw [scalar_apply, hr, map_zero]
  have ht : tracelessRicci r = 0 := by rw [tracelessRicci_apply, hr, hs]; ext; simp
  simp [boehmWilkingDeformation_apply, scalarPart_apply, tracelessRicciPart_apply, hs, ht]

/-- $`\mathcal{l}_{a,b}` multiplies the constant-curvature tensor by $`1 + 2 (n - 1) a`. -/
@[simp] theorem boehmWilkingDeformation_constantCurvature (a b : ℝ) :
    boehmWilkingDeformation a b (constantCurvature V) =
      (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) • constantCurvature V := by
  by_cases h1 : Module.finrank ℝ V ≤ 1
  · simp [isAlgebraicCurvature_constantCurvature.eq_zero_of_finrank_le_one h1]
  have hn : (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr (by norm_cast; omega))
  have hs : scalarPart (constantCurvature V) = constantCurvature V := by
    rw [scalarPart_apply, scalar_constantCurvature, div_self hn, one_smul]
  have ht : tracelessRicciPart (constantCurvature V) = 0 := by
    rw [← hs, tracelessRicciPart_scalarPart]
  rw [boehmWilkingDeformation_apply, hs, ht, smul_zero, add_zero, add_smul, one_smul]

/-- The bivector operator of $`\mathcal{l}_{a,b} r` is
$`R + 2 (n - 1) a R_I + (n - 2) b R_{\operatorname{Ric}_0}`, with
$`R_I = (\operatorname{Scal} / (n (n - 1))) \cdot (\operatorname{id} \wedge \operatorname{id})` and
$`R_{\operatorname{Ric}_0} = (2 / (n - 2)) \cdot (\operatorname{Ric}_0^\sharp \wedge \operatorname{id})`.
-/
theorem curvatureEndomorphism_boehmWilkingDeformation (a b : ℝ) (r : FourTensor V) :
    curvatureEndomorphism (boehmWilkingDeformation a b r) =
      curvatureEndomorphism r +
        (2 * ((Module.finrank ℝ V : ℝ) - 1) * a) •
          ((scalar r / (Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 1))) •
            exteriorPower.symmMap₂ LinearMap.id LinearMap.id) +
        (((Module.finrank ℝ V : ℝ) - 2) * b) •
          ((2 / ((Module.finrank ℝ V : ℝ) - 2)) •
            exteriorPower.symmMap₂ (tracelessRicciEndomorphism r) LinearMap.id) := by
  rw [boehmWilkingDeformation_apply, map_add, map_add, map_smul, map_smul,
    curvatureEndomorphism_scalarPart, curvatureEndomorphism_tracelessRicciPart]

/-! ### Composition and invertibility -/

/-- $`\mathcal{l}_{0,0}` is the identity. -/
@[simp] theorem boehmWilkingDeformation_zero_zero :
    boehmWilkingDeformation (V := V) 0 0 = LinearMap.id := by
  ext1 r
  simp [boehmWilkingDeformation_apply]

/-- *Composition law*: $`\mathcal{l}_{a,b} \circ \mathcal{l}_{a',b'} = \mathcal{l}_{a'',b''}`, where
the eigenfactors multiply, $`1 + 2 (n - 1) a'' = (1 + 2 (n - 1) a) (1 + 2 (n - 1) a')` and
$`1 + (n - 2) b'' = (1 + (n - 2) b) (1 + (n - 2) b')`. -/
theorem boehmWilkingDeformation_comp (a b a' b' : ℝ) :
    boehmWilkingDeformation (V := V) a b ∘ₗ boehmWilkingDeformation a' b' =
      boehmWilkingDeformation (a + a' + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a * a')
        (b + b' + ((Module.finrank ℝ V : ℝ) - 2) * b * b') := by
  ext1 r
  rw [LinearMap.comp_apply, boehmWilkingDeformation_eq_weyl_add a b,
    weyl_boehmWilkingDeformation, tracelessRicciPart_boehmWilkingDeformation,
    scalarPart_boehmWilkingDeformation, boehmWilkingDeformation_eq_weyl_add]
  module

/-- Two Böhm–Wilking deformations commute. -/
theorem boehmWilkingDeformation_comp_comm (a b a' b' : ℝ) :
    boehmWilkingDeformation (V := V) a b ∘ₗ boehmWilkingDeformation a' b' =
      boehmWilkingDeformation a' b' ∘ₗ boehmWilkingDeformation a b := by
  rw [boehmWilkingDeformation_comp, boehmWilkingDeformation_comp]
  congr 1 <;> ring

/-- $`\mathcal{l}_{-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b)}` is a right inverse of
$`\mathcal{l}_{a,b}` when both eigenfactors are nonzero. -/
theorem boehmWilkingDeformation_comp_inv {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) :
    boehmWilkingDeformation (V := V) a b ∘ₗ
        boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
          (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b)) =
      LinearMap.id := by
  rw [boehmWilkingDeformation_comp, ← boehmWilkingDeformation_zero_zero]
  congr 1
  · linear_combination (-a) * mul_inv_cancel₀ ha
  · linear_combination (-b) * mul_inv_cancel₀ hb

/-- $`\mathcal{l}_{-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b)}` is a left inverse of
$`\mathcal{l}_{a,b}` when both eigenfactors are nonzero. -/
theorem boehmWilkingDeformation_inv_comp {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) :
    boehmWilkingDeformation (V := V)
        (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
        (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b)) ∘ₗ
      boehmWilkingDeformation a b = LinearMap.id := by
  rw [boehmWilkingDeformation_comp_comm, boehmWilkingDeformation_comp_inv ha hb]

/-- The Böhm–Wilking deformation $`\mathcal{l}_{a,b}` as a continuous linear automorphism of
{lean}`FourTensor V`, for parameters whose eigenfactors $`1 + 2 (n - 1) a` and $`1 + (n - 2) b` are
nonzero. Its inverse is $`\mathcal{l}_{-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b)}`. -/
def boehmWilkingDeformationEquiv {a b : ℝ} (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) : FourTensor V ≃L[ℝ] FourTensor V :=
  (LinearEquiv.ofLinearMap (boehmWilkingDeformation a b)
    (boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
      (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b)))
    (boehmWilkingDeformation_comp_inv ha hb)
    (boehmWilkingDeformation_inv_comp ha hb)).toContinuousLinearEquiv

/-- {name}`boehmWilkingDeformationEquiv` applies $`\mathcal{l}_{a,b}`. -/
@[simp] theorem boehmWilkingDeformationEquiv_apply {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) (r : FourTensor V) :
    boehmWilkingDeformationEquiv ha hb r = boehmWilkingDeformation a b r := (rfl)

/-- The inverse of {name}`boehmWilkingDeformationEquiv` applies
$`\mathcal{l}_{-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b)}`. -/
@[simp] theorem boehmWilkingDeformationEquiv_symm_apply {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) (r : FourTensor V) :
    (boehmWilkingDeformationEquiv ha hb).symm r =
      boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
        (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b)) r := (rfl)

/-! ### Algebraic curvature tensors -/

/-- $`\mathcal{l}_{a,b}` maps algebraic curvature tensors to algebraic curvature tensors. -/
theorem IsAlgebraicCurvature.boehmWilkingDeformation {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (a b : ℝ) :
    IsAlgebraicCurvature (FourTensor.boehmWilkingDeformation a b r) :=
  mem_algebraicCurvatureSubmodule.mp <| (algebraicCurvatureSubmodule V).add_mem
    ((algebraicCurvatureSubmodule V).add_mem (mem_algebraicCurvatureSubmodule.mpr hr)
      (Submodule.smul_mem _ _
        (mem_algebraicCurvatureSubmodule.mpr (isAlgebraicCurvature_scalarPart r))))
    (Submodule.smul_mem _ _ (mem_algebraicCurvatureSubmodule.mpr hr.tracelessRicciPart))

/-- The Böhm–Wilking deformation $`\mathcal{l}_{a,b}` restricted to a continuous linear automorphism
of {lean}`algebraicCurvatureSubmodule V`, for nonzero eigenfactors $`1 + 2 (n - 1) a` and
$`1 + (n - 2) b`. -/
def algebraicCurvatureBoehmWilkingEquiv {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) :
    algebraicCurvatureSubmodule V ≃L[ℝ] algebraicCurvatureSubmodule V :=
  ContinuousLinearEquiv.ofSubmodules (boehmWilkingDeformationEquiv ha hb) _ _ <| le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun r hr ↦ mem_algebraicCurvatureSubmodule.mpr <|
      (mem_algebraicCurvatureSubmodule.mp hr).boehmWilkingDeformation a b)
    fun r hr ↦ ⟨(boehmWilkingDeformationEquiv ha hb).symm r, by
      rw [SetLike.mem_coe, boehmWilkingDeformationEquiv_symm_apply]
      exact mem_algebraicCurvatureSubmodule.mpr <|
        (mem_algebraicCurvatureSubmodule.mp hr).boehmWilkingDeformation _ _,
      (boehmWilkingDeformationEquiv ha hb).apply_symm_apply r⟩

/-- {name}`algebraicCurvatureBoehmWilkingEquiv` applies $`\mathcal{l}_{a,b}`. -/
@[simp] theorem coe_algebraicCurvatureBoehmWilkingEquiv_apply {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) (r : algebraicCurvatureSubmodule V) :
    (algebraicCurvatureBoehmWilkingEquiv ha hb r : FourTensor V) =
      boehmWilkingDeformation a b r := by
  simp [algebraicCurvatureBoehmWilkingEquiv]

/-- The inverse of {name}`algebraicCurvatureBoehmWilkingEquiv` applies
$`\mathcal{l}_{-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b)}`. -/
@[simp] theorem coe_algebraicCurvatureBoehmWilkingEquiv_symm_apply {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) (r : algebraicCurvatureSubmodule V) :
    ((algebraicCurvatureBoehmWilkingEquiv ha hb).symm r : FourTensor V) =
      boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
        (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b)) r := by
  simp [algebraicCurvatureBoehmWilkingEquiv]

/-! ### The deformed 2-nonnegative cone -/

section TwoNonneg

open scoped RealInnerProductSpace

/-- If the curvature operator of {lean}`r` satisfies
$`\langle R \omega, \omega \rangle \ge \mu (\|\omega\|^2 - 2 \langle v, \omega \rangle^2)` with
$`\mu \ge 0` and $`\|v\| \le 1`, then $`\operatorname{Ric}(u, u) \ge (n - 3) \mu \|u\|^2`. -/
private theorem mul_norm_sq_le_ricci_of_le_inner_curvatureEndomorphism {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) {μ : ℝ} (hμ : 0 ≤ μ) {v : ⋀[ℝ]^2 V} (hv : ‖v‖ ≤ 1)
    (hR : ∀ ω, μ * (‖ω‖ ^ 2 - 2 * ⟪v, ω⟫ ^ 2) ≤ ⟪curvatureEndomorphism r ω, ω⟫) (u : V) :
    ((Module.finrank ℝ V : ℝ) - 3) * μ * ‖u‖ ^ 2 ≤ ricci r u u := by
  suffices hunit : ∀ e : V, ‖e‖ = 1 → ((Module.finrank ℝ V : ℝ) - 3) * μ ≤ ricci r e e by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rw [ricci_apply_self_eq_norm_sq_mul, mul_comm (‖u‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right (hunit _ ?_) (sq_nonneg _)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  intro e he
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ).mpr
      ⟨e, norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩).ne'
  obtain ⟨b, hb₀⟩ := exists_orthonormalBasis_fin_apply_zero_eq hm he
  -- In the frame `b` with `b 0 = e`, the wedges `b (j + 1) ∧ e` are orthonormal, so by Bessel's
  -- inequality their squared inner products with `v` sum to at most `‖v‖² ≤ 1`.
  have hon : Orthonormal ℝ fun j : Fin m ↦ exteriorPower.ιMulti ℝ 2 ![b j.succ, e] := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [exteriorPower.inner_ιMulti_two, ← hb₀]
    simp [b.inner_eq_ite, Fin.succ_ne_zero, eq_comm (a := (0 : Fin (m + 1)))]
  have hbessel : ∑ j : Fin m, ⟪v, exteriorPower.ιMulti ℝ 2 ![b j.succ, e]⟫ ^ 2 ≤ 1 := by
    have := hon.sum_inner_products_le (x := v) (s := Finset.univ)
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm v] at this
    nlinarith [norm_nonneg v]
  have hsum := b.sum_norm_sq_ιMulti_two e
  rw [Fintype.card_fin, he, Fin.sum_univ_succ, hb₀] at hsum
  rw [ricci_eq_sum_inner_curvatureEndomorphism_of_antisymm b hr.antisymm_first
    hr.antisymm_last, Fin.sum_univ_succ, hb₀]
  have hterm := Finset.sum_le_sum fun (j : Fin m) (_ : j ∈ Finset.univ) ↦
    hR (exteriorPower.ιMulti ℝ 2 ![b j.succ, e])
  have hee : exteriorPower.ιMulti ℝ 2 ![e, e] = 0 :=
    (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
  simp only [hee, norm_zero, map_zero, inner_zero_left, zero_add] at hsum ⊢
  rw [hm]
  push_cast at hsum ⊢
  nlinarith

/-- If the curvature operator of {lean}`r` satisfies
$`\langle R \omega, \omega \rangle \ge \mu (\|\omega\|^2 - 2 \langle v, \omega \rangle^2)` with
$`\mu \ge 0` and $`\|v\| \le 1`, then $`\operatorname{Scal} \ge (n (n - 1) - 4) \mu`. -/
private theorem mul_le_scalar_of_le_inner_curvatureEndomorphism {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) {μ : ℝ} (hμ : 0 ≤ μ) {v : ⋀[ℝ]^2 V} (hv : ‖v‖ ≤ 1)
    (hR : ∀ ω, μ * (‖ω‖ ^ 2 - 2 * ⟪v, ω⟫ ^ 2) ≤ ⟪curvatureEndomorphism r ω, ω⟫) :
    μ * ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) - 4) ≤ scalar r := by
  -- `Scal = 2 tr R`, and the trace is a sum over an orthonormal basis `f` of `⋀²V`, of
  -- cardinality `n (n - 1) / 2`, whose squared inner products with `v` sum to `‖v‖² ≤ 1`.
  set f := stdOrthonormalBasis ℝ (⋀[ℝ]^2 V)
  rw [hr.scalar_eq_two_mul_trace_curvatureEndomorphism, LinearMap.trace_eq_sum_inner _ f]
  have hterm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hR (f i)
  simp only [f.orthonormal.1, one_pow, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    f.sum_sq_inner_left, real_inner_comm] at hterm
  have hN : (Module.finrank ℝ (⋀[ℝ]^2 V) : ℝ) =
      (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) / 2 := by
    rw [exteriorPower.finrank_eq, Nat.cast_choose_two]
  rw [hN] at hterm
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv : ‖v‖ ^ 2 ≤ 1) hμ]

/-- *The Böhm–Wilking deformation of a 2-nonnegative curvature operator* (Böhm–Wilking, proof of
Corollary 3.3). Let {lean}`r` be an algebraic curvature tensor with 2-nonnegative curvature operator
on a space of dimension $`n`. If $`0 \le b \le a` and
$`n (1 - 2 (n - 3) b) \le 2 (a - b) (n^2 - n - 4)`, then $`\mathcal{l}_{a,b}(r)` has nonnegative
curvature operator. The parameter condition forces $`n \ne 1, 2`. -/
theorem boehmWilkingDeformation_mem_nonnegCurvatureOperatorCone
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ twoNonnegCurvatureOperatorCone V) {a b : ℝ}
    (hb : 0 ≤ b) (hab : b ≤ a)
    (h : (Module.finrank ℝ V : ℝ) * (1 - 2 * ((Module.finrank ℝ V : ℝ) - 3) * b) ≤
      2 * (a - b) * ((Module.finrank ℝ V : ℝ) ^ 2 - Module.finrank ℝ V - 4)) :
    (⟨boehmWilkingDeformation a b r.val, mem_algebraicCurvatureSubmodule.mpr
      ((mem_algebraicCurvatureSubmodule.mp r.property).boehmWilkingDeformation a b)⟩ :
      algebraicCurvatureSubmodule V) ∈ nonnegCurvatureOperatorCone V := by
  have hR := mem_algebraicCurvatureSubmodule.mp r.property
  set n : ℝ := (Module.finrank ℝ V : ℝ) with hn
  -- The hypothesis fails in dimensions one and two.
  have hn2 : Module.finrank ℝ V ≠ 2 := fun h2 ↦ by
    rw [hn, h2] at h; push_cast at h; nlinarith
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · -- In dimension zero, `⋀²V` is zero.
    have : Subsingleton (⋀[ℝ]^2 V) := Module.finrank_zero_iff.mp (by
      rw [exteriorPower.finrank_eq, h0]; rfl)
    exact mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ by simp [Subsingleton.elim ω 0]
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hpos
  -- The curvature operator is bounded below by `μ (id - 2 ⟪v, ·⟫ v)`, and so are Ric and Scal.
  obtain ⟨μ, hμ, v, hv, hRv⟩ :=
    LinearMap.exists_mul_le_inner_map_self_of_twoNonneg (mem_twoNonnegCurvatureOperatorCone.mp hr)
  have hric := mul_norm_sq_le_ricci_of_le_inner_curvatureEndomorphism hR hμ hv hRv
  have hscal := mul_le_scalar_of_le_inner_curvatureEndomorphism hR hμ hv hRv
  -- `Ric - (n - 3) μ g` is positive semidefinite, so its product with `g` is nonnegative.
  set c := (n - 3) * μ
  have hpsd := mem_nonnegCurvatureOperatorCone.mp
    (kulkarniNomizu_innerₗ_mem_nonnegCurvatureOperatorCone
      (hR.isSymm_ricci.sub (isSymm_innerₗ.smul c)) fun u ↦ by
        simpa [real_inner_self_eq_norm_sq, mul_comm] using sub_nonneg.mpr (hric u))
  -- Split `ℓ_(a,b) r = r + b (Ric - c g) ⊙ g + 2 (b c + (a - b) Scal / n) I`.
  have hsplit : boehmWilkingDeformation a b r.val = r.val +
      b • kulkarniNomizu (ricci r.val - c • innerₗ V) (innerₗ V) +
      (2 * (b * c + (a - b) * (scalar r.val / n))) • constantCurvature V := by
    rw [boehmWilkingDeformation_apply_eq_add_kulkarniNomizu hn2]
    refine ext_vec fun u v z w ↦ ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_apply,
      smul_apply, kulkarniNomizu_apply, tracelessRicci_apply_apply, innerₗ_apply_apply,
      smul_eq_mul, hn, LinearMap.sub_apply, constantCurvature_apply]
    ring
  refine mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ ?_
  have h1 := hpsd ω
  have h2 := hRv ω
  have hvω : ⟪v, ω⟫ ^ 2 ≤ ‖ω‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm v ω, abs_nonneg ⟪v, ω⟫, sq_abs ⟪v, ω⟫, norm_nonneg v,
      norm_nonneg ω, mul_le_mul_of_nonneg_right hv (norm_nonneg ω)]
  simp only [hsplit, map_add, map_smul, curvatureEndomorphism_constantCurvature,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h1 ⊢
  -- The coefficient of `‖ω‖²` is nonnegative by the hypothesis on `a, b`.
  have hcoef : 0 ≤ -μ + 2 * (b * c + (a - b) * (scalar r.val / n)) := by
    have hs : μ * (n * (n - 1) - 4) ≤ n * (scalar r.val / n) := by
      rwa [mul_div_cancel₀ _ hnpos.ne']
    rw [← mul_le_mul_iff_of_pos_left hnpos, mul_zero]
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab), mul_le_mul_of_nonneg_left h hμ]
  nlinarith [mul_nonneg hb h1, mul_nonneg hcoef (sq_nonneg ‖ω‖), mul_le_mul_of_nonneg_left hvω hμ]

/-- *The endpoint of the Böhm–Wilking deformation of the 2-nonnegative cone* (Böhm–Wilking, proof of
Corollary 3.3). In dimension $`n \ge 4`, on the parameter curve $`2 a = 2 b + (n - 2) b^2` with
$`0 \le b` and $`n (n - 2) b^2 + 4 b \ge 2`, that is
$`b \ge (\sqrt{2 n (n - 2) + 4} - 2) / (n (n - 2))`, the deformation $`\mathcal{l}_{a,b}` maps the
cone of 2-nonnegative curvature operators into the cone of nonnegative curvature operators. At
$`b = (\sqrt{2 n (n - 2) + 4} - 2) / (n (n - 2))` this cone $`\mathcal{l}_{a,b}(C_2)` is also
invariant under the reaction ODE once $`C_2` is
({name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.DeformedCone")}`TauCeti.FourTensor.isReactionInvariant_image_boehmWilkingDeformation`).
-/
theorem image_boehmWilkingDeformation_subset_nonnegCurvatureOperatorCone
    (hn : 4 ≤ Module.finrank ℝ V) {a b : ℝ} (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2)
    (hb' : 2 ≤ (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 + 4 * b) :
    boehmWilkingDeformation a b '' (Subtype.val '' (twoNonnegCurvatureOperatorCone V :
      Set (algebraicCurvatureSubmodule V))) ⊆
      Subtype.val '' (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) := by
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  have hn4 : (4 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  refine ⟨_, boehmWilkingDeformation_mem_nonnegCurvatureOperatorCone hr hb (by nlinarith) ?_, rfl⟩
  -- With `2 (a - b) = (n - 2) b²`, the condition follows from `n (n - 2) b² + 4 b ≥ 2` and
  -- `(n - 4) b ≥ 0`.
  nlinarith [mul_le_mul_of_nonneg_left hb' (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V - 4) hb)
      (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V),
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V - 4)
      (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V - 2)) (sq_nonneg b))
      (by linarith : (0 : ℝ) ≤ Module.finrank ℝ V + 2)]

end TwoNonneg

end TauCeti.FourTensor

namespace LinearIsometryEquiv

open TauCeti TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Böhm–Wilking deformation is equivariant under linear isometric equivalences; in
particular it commutes with the action of the orthogonal group $`O(n)`. -/
theorem boehmWilkingDeformation_compContinuousLinearMap (e : W ≃ₗᵢ[ℝ] V) (a b : ℝ)
    (r : FourTensor V) :
    boehmWilkingDeformation a b
        (r.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) =
      (boehmWilkingDeformation a b r).compContinuousLinearMap fun _ ↦
        e.toLinearIsometry.toContinuousLinearMap := by
  ext m
  simp [boehmWilkingDeformation_apply, e.scalarPart_compContinuousLinearMap,
    e.tracelessRicciPart_compContinuousLinearMap, e.toLinearEquiv.finrank_eq]

end LinearIsometryEquiv
