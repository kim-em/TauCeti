/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The Yamabe constant of the sphere

Let $`|S^n|` be the area of the unit round sphere $`S^n \subseteq \mathbb{R}^{n+1}`
({name}`TauCeti.roundSphereVolume`), its normalized $`n`-dimensional Hausdorff measure. The _Yamabe
constant of the sphere_ is

$`Y(S^n) = n (n - 1) |S^n|^{2 / n}`.

For $`n > 2` it is the value of the Yamabe quotient
$`Q(u) = \int (a_n |du|^2 + \operatorname{Scal} u^2) / \|u\|_{p_n}^2` of the round metric (scalar
curvature $`n(n - 1)`) at a constant function $`u`; it is the sharp constant of the Euclidean
Sobolev inequality $`a_n \int |du|^2 \ge Y(S^n) \|u\|_{p_n}^2` and the upper bound for the Yamabe
invariant of every closed $`n`-manifold. Neither of these facts is proved here; they are the reasons
for introducing the constant.

## Main declarations

* {forward}`TauCeti.Yamabe.sphereYamabeConstant`: the constant $`Y(S^n)`, with its positivity for
  $`n > 1`.

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §2–§3.
-/

public section

noncomputable section

namespace TauCeti.Yamabe

/-- The *Yamabe constant of the sphere*, $`Y(S^n) = n (n - 1) |S^n|^{2 / n}`, where $`|S^n|` is
the area {lean}`TauCeti.roundSphereVolume n` of the unit round sphere. -/
def sphereYamabeConstant (n : ℕ) : ℝ :=
  n * (n - 1) * roundSphereVolume n ^ (2 / (n : ℝ))

/-- Unfolding lemma for {name}`TauCeti.Yamabe.sphereYamabeConstant`. -/
theorem sphereYamabeConstant_def (n : ℕ) :
    sphereYamabeConstant n = n * (n - 1) * roundSphereVolume n ^ (2 / (n : ℝ)) :=
  (rfl)

/-- The Yamabe constant of the sphere is positive in every dimension $`n > 1`. -/
theorem sphereYamabeConstant_pos {n : ℕ} (hn : 1 < n) : 0 < sphereYamabeConstant n := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  have := roundSphereVolume_pos n
  rw [sphereYamabeConstant_def]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)

/-- $`Y(S^n) |S^n|^{(n - 2) / n} = n (n - 1) |S^n|`. For $`n > 2` the exponent
$`(n - 2) / n` is $`2 / p_n`, with $`p_n = 2 n / (n - 2)`. For $`n = 0` both sides are $`0`. -/
theorem sphereYamabeConstant_mul_roundSphereVolume_rpow {n : ℕ} :
    sphereYamabeConstant n * roundSphereVolume n ^ (((n : ℝ) - 2) / n) =
      n * (n - 1) * roundSphereVolume n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sphereYamabeConstant_def]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hexp : 2 / (n : ℝ) + ((n : ℝ) - 2) / n = 1 := by
    field_simp
    ring
  rw [sphereYamabeConstant_def, mul_assoc, ← Real.rpow_add (roundSphereVolume_pos n), hexp,
    Real.rpow_one]

end TauCeti.Yamabe
