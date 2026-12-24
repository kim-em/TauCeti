/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The round sphere of radius $`r`

The round $`n`-sphere $`S^n(r)` of radius $`r > 0` is the unit sphere $`S^n` of a real inner product
space $`E` of dimension $`n + 1`, carrying $`r^2` times its round metric. This is the metric induced
by the embedding $`p \mapsto r \cdot p` of the unit sphere into $`E`, whose image is the sphere of
radius $`r`.

Since the unit sphere has scalar curvature $`n(n - 1)` and multiplying a metric by $`c > 0`
multiplies its scalar curvature by $`c^{-1}`, the scalar curvature of $`S^n(r)` is
$`n (n - 1) / r^2`. Hence $`S^n(r)` has positive scalar curvature exactly when $`n \ge 2`: the
two-point sphere $`S^0` and the circle $`S^1` are flat.

Likewise the unit sphere has constant sectional curvature $`1`, and multiplying a metric by $`c > 0`
multiplies its sectional curvature by $`c^{-1}`, so $`S^n(r)` has constant sectional curvature
$`1 / r^2`.

## Main definitions

* {forward}`TauCeti.sphereRoundMetricOfRadius`: the round metric of radius $`r` on the unit sphere.

## Main statements

* {forward}`TauCeti.sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul`: the round metric of
  radius $`r` is induced by the embedding $`p \mapsto r \cdot p`.
* {forward}`TauCeti.isConstantCurvatureTensor_sphereRoundMetricOfRadius` and
  {forward}`TauCeti.hasConstantSectionalCurvature_sphereRoundMetricOfRadius`: the round sphere of
  radius $`r` has constant sectional curvature $`1 / r^2`.
* {forward}`TauCeti.scalarCurvature_sphereRoundMetricOfRadius`: the round $`n`-sphere of radius $`r`
  has scalar curvature $`n (n - 1) / r^2`.
* {forward}`TauCeti.ricciTensor_sphereRoundMetricOfRadius`: it is Einstein with constant
  $`(n - 1) / r^2`.
* {forward}`TauCeti.hasPositiveScalarCurvature_sphereRoundMetricOfRadius_iff`: the round $`n`-sphere
  of radius $`r` has positive scalar curvature if and only if $`2 \le n`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 3 (the round sphere of radius $`R`) and Chapter 8 (its curvature).
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {r : ℝ}

/-- The round metric of radius $`r > 0` on the unit {lean}`n`-sphere: $`r^2` times the round metric.
It is the metric induced by the embedding $`p \mapsto r \cdot p` onto the sphere of radius
{lean}`r`; see {forward}`sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul`. -/
def sphereRoundMetricOfRadius (r : ℝ) (hr : 0 < r) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
  ((sphereRoundMetric (E := E)).ofLE le_top).rescale (fun _ ↦ r ^ 2) contMDiff_const
    fun _ ↦ pow_pos hr 2

/-- Unfolding lemma for {name}`sphereRoundMetricOfRadius`. -/
theorem sphereRoundMetricOfRadius_def (hr : 0 < r) :
    sphereRoundMetricOfRadius (E := E) (n := n) r hr =
      ((sphereRoundMetric (E := E)).ofLE le_top).rescale (fun _ ↦ r ^ 2) contMDiff_const
        fun _ ↦ pow_pos hr 2 :=
  (rfl)

/-- The round metric of radius {lean}`r` is $`r^2` times the round inner product. -/
@[simp]
theorem sphereRoundMetricOfRadius_inner (hr : 0 < r) (p : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) p) :
    (sphereRoundMetricOfRadius r hr).inner p v w = r ^ 2 * inner ℝ v w := by
  rw [sphereRoundMetricOfRadius, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

/-- Multiplying the round metric of radius {lean}`r` by the constant $`c^2` gives the round metric
of radius $`c \cdot r`. -/
theorem rescale_sphereRoundMetricOfRadius {c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ pow_pos hc 2) =
      sphereRoundMetricOfRadius (c * r) (mul_pos hc hr) := by
  ext p v w
  rw [ContMDiffRiemannianMetric.rescale_inner, sphereRoundMetricOfRadius_inner,
    sphereRoundMetricOfRadius_inner, ← mul_assoc, ← mul_pow]

/-- The differential of $`q \mapsto r \cdot q` on the unit sphere is {lean}`r` times the
differential of the inclusion of the unit sphere. -/
theorem mvfderiv_const_smul_coe_sphere (r : ℝ) (p : sphere (0 : E) 1) :
    mvfderiv (𝓡 n) (fun q : sphere (0 : E) 1 ↦ r • (q : E)) p =
      r • mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p := by
  have hι := (contMDiff_coe_sphere (E := E) (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
  simp [mvfderiv_fun_smul mdifferentiableAt_const hι, mvfderiv_const]

/-- The round metric of radius {lean}`r` is the metric induced by the embedding
$`p \mapsto r \cdot p` of the unit sphere into {lean}`E`, whose image is the sphere of radius
{lean}`r`. -/
theorem sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul (hr : 0 < r)
    (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p) :
    (sphereRoundMetricOfRadius r hr).inner p v w =
      inner ℝ (mvfderiv (𝓡 n) (fun q : sphere (0 : E) 1 ↦ r • (q : E)) p v)
        (mvfderiv (𝓡 n) (fun q : sphere (0 : E) 1 ↦ r • (q : E)) p w) := by
  rw [mvfderiv_const_smul_coe_sphere, smul_apply, smul_apply,
    real_inner_smul_left, real_inner_smul_right, sphereRoundMetricOfRadius_inner,
    inner_tangentSpace_sphere, ← mul_assoc, sq]

/-- The round sphere of radius {lean}`r` has the constant-curvature tensor with parameter
$`1 / r^2`: $`R(w, u) v = r^{-2} (\langle u, v \rangle w - \langle w, v \rangle u)` for its metric
$`\langle \cdot, \cdot \rangle`. -/
theorem isConstantCurvatureTensor_sphereRoundMetricOfRadius (hr : 0 < r) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).IsConstantCurvatureTensor (r ^ 2)⁻¹ := by
  rw [sphereRoundMetricOfRadius,
    ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff _ (pow_pos hr 2),
    mul_inv_cancel₀ (pow_pos hr 2).ne']
  exact isConstantCurvatureTensor_sphereRoundMetric_ofLE

/-- *Sectional curvature of the round sphere.* The round sphere of radius {lean}`r` has constant
sectional curvature $`1 / r^2`. -/
theorem hasConstantSectionalCurvature_sphereRoundMetricOfRadius (hr : 0 < r) :
    letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
    CovariantDerivative.HasConstantSectionalCurvature
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)) (r ^ 2)⁻¹ :=
  letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
  CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub _ _ _
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hr))

/-- *Scalar curvature of the round sphere.* The round {lean}`n`-sphere of radius {lean}`r` has
scalar curvature $`n (n - 1) / r^2`. -/
@[simp]
theorem scalarCurvature_sphereRoundMetricOfRadius (hr : 0 < r) (p : sphere (0 : E) 1) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).scalarCurvature p =
      n * ((n : ℝ) - 1) / r ^ 2 := by
  rw [sphereRoundMetricOfRadius, ContMDiffRiemannianMetric.scalarCurvature_rescale_const,
    scalarCurvature_sphereRoundMetric_ofLE, inv_mul_eq_div]
  exact pow_pos hr 2

/-- The round {lean}`n`-sphere of radius {lean}`r` is Einstein with constant $`(n - 1) / r^2`. -/
theorem ricciTensor_sphereRoundMetricOfRadius (hr : 0 < r) (p : sphere (0 : E) 1)
    (u v : TangentSpace (𝓡 n) p) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).ricciTensor p u v) =
    (((n : ℝ) - 1) / r ^ 2) * (sphereRoundMetricOfRadius r hr).inner p u v := by
  let _ : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
  have hdim : finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  rw [CovariantDerivative.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub _ p (r ^ 2)⁻¹
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hr) p), hdim]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
    ContMDiffRiemannianMetric.inner_riemannianBundle]
  rw [div_eq_mul_inv]

/-- The round {lean}`n`-sphere of radius {lean}`r` has positive scalar curvature if and only if
$`2 \le n`. -/
@[simp]
theorem hasPositiveScalarCurvature_sphereRoundMetricOfRadius_iff (hr : 0 < r) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveScalarCurvature ↔ 2 ≤ n := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  obtain ⟨p⟩ : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hpos (m : ℕ) : 0 < (m : ℝ) * ((m : ℝ) - 1) ↔ 2 ≤ m := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra! hm
      interval_cases m <;> simp at h
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h
      exact mul_pos (by linarith) (by linarith)
  simp only [ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff,
    scalarCurvature_sphereRoundMetricOfRadius, div_pos_iff_of_pos_right (pow_pos hr 2), hpos]
  exact ⟨fun h ↦ h p, fun h _ ↦ h⟩

/-- The round {lean}`n`-sphere of every radius has positive scalar curvature when $`2 \le n`. -/
theorem hasPositiveScalarCurvature_sphereRoundMetricOfRadius (hr : 0 < r) (hn : 2 ≤ n) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveScalarCurvature :=
  (hasPositiveScalarCurvature_sphereRoundMetricOfRadius_iff hr).2 hn

end TauCeti
