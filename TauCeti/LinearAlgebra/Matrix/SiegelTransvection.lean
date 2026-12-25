/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import Mathlib.Tactic.Module
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary Siegel transformations

Let $`\sigma` be a ring endomorphism of a commutative ring $`R`, let $`Q` be a square matrix over
$`R`, and write $`B(x, y) = \sigma(x)^T Q y` for the $`\sigma`-sesquilinear form
$`(\sigma \circ x) \cdot (Q y)` of Gram matrix $`Q`. A unitary transvection
$`\tau_{u,c} = 1 + c u (\sigma(u)^T Q)` ({name}`Matrix.unitaryTransvection`) adds a multiple of an
isotropic vector $`u` and fixes $`u^\perp` pointwise. To move isotropic vectors having a fixed
nonzero pairing with $`u`—while fixing $`u` and acting trivially on $`u^\perp / R \cdot u`—one uses
the *Siegel transformation* (also called an *Eichler transvection*): for vectors $`u`, $`w`, a sign
scalar $`\varepsilon`, and a scalar $`c`,

```
S(u, w, c) : v ↦ v + B(u, v) (w + c u) - ε B(w, v) u,
S(u, w, c) = 1 + (w + c u) (σ(u)ᵀ Q) - ε u (σ(w)ᵀ Q).
```

This is {forward_lean}`Matrix.siegelTransvection Q σ ε u w c`. For $`w = 0`
it reduces to the unitary transvection $`\tau_{u,c}`
({forward}`Matrix.siegelTransvection_zero_eq_unitaryTransvection`). When $`u` is
isotropic ($`B(u, u) = 0`), the two rank-one perturbations in $`S(u, w, c)` have orthogonal inner
vectors and factor as $`(1 + (w + c u) (\sigma(u)^T Q)) (1 - \varepsilon u (\sigma(w)^T Q))`
({forward}`Matrix.siegelTransvection_eq_mul`); when moreover $`B(u, w) = 0` and $`B(w, u) = 0`, each
factor has determinant one, so $`S(u, w, c)` has determinant one
({forward}`Matrix.det_siegelTransvection`) and fixes $`u`
({forward}`Matrix.siegelTransvection_mulVec_self`).

For a fixed isotropic $`u`, composition on vectors $`w` orthogonal to $`u` obeys the Heisenberg law

```
S(u, w₁, c₁) S(u, w₂, c₂) = S(u, w₁ + w₂, c₁ + c₂ - ε B(w₁, w₂))
```

({forward}`Matrix.siegelTransvection_mul_siegelTransvection`), and a matrix $`g` preserving $`B`
conjugates $`S(u, w, c)` to $`S(g(u), g(w), c)` ({forward}`Matrix.mul_siegelTransvection`). When
$`\sigma` is an involution, $`Q` is $`\varepsilon`-Hermitian ($`\sigma(Q)^T = \varepsilon Q`), and
$`B(u, u) = B(u, w) = 0`, the isometry defect of $`S(u, w, c)` is
$`(c + \varepsilon \sigma(c) + \varepsilon B(w, w)) (Q u) (\sigma(u)^T Q)`
({forward}`Matrix.transpose_map_siegelTransvection_mul_mul`), so $`S(u, w, c)` preserves $`B`
whenever $`c + \varepsilon \sigma(c) + \varepsilon B(w, w) = 0`
({forward}`Matrix.transpose_map_siegelTransvection_mul_mul_self`).

In a unitary space over a field, Siegel transformations supply special isometries fixing $`u` that
move isotropic vectors sharing a given nonzero pairing with $`u`, including in Witt index one where
every vector of $`u^\perp` outside $`K \cdot u` is anisotropic and the only unitary transvections
fixing $`u` are those along $`u`.
{module -checked}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Primitive` uses them to
prove transitivity of the point stabilizer in the special isometry group of $`Q` with respect to
$`\sigma` on each orthogonality class off $`K \cdot u` and the resulting primitivity of the special
unitary group on its isotropic points.

## Main definitions

* {forward}`Matrix.siegelTransvection`: the matrix
  $`1 + (w + c u) (\sigma(u)^T Q) - \varepsilon u (\sigma(w)^T Q)`.

## Main results

* {forward}`Matrix.siegelTransvection_zero_eq_unitaryTransvection`: $`S(u, 0, c) = \tau_{u,c}`.
* {forward}`Matrix.siegelTransvection_mulVec`: the action
  $`v \mapsto v + B(u, v) (w + c u) - \varepsilon B(w, v) u`.
* {forward}`Matrix.siegelTransvection_mulVec_self`: $`S(u, w, c)` fixes $`u` when
  $`B(u, u) = B(w, u) = 0`.
* {forward}`Matrix.siegelTransvection_add_smul` and {forward}`Matrix.siegelTransvection_smul_left`:
  shifting $`w` by $`a u` shifts $`c` to $`c + a - \varepsilon \sigma(a)`, and for involutive
  $`\sigma`, rescaling $`u` by $`a` rescales $`w` by $`\sigma(a)` and $`c` by $`a \sigma(a)`.
* {forward}`Matrix.siegelTransvection_eq_mul` and {forward}`Matrix.det_siegelTransvection`:
  two-factor product for isotropic $`u`, and determinant one when $`B(u, w) = B(w, u) = 0`.
* {forward}`Matrix.siegelTransvection_mul_siegelTransvection`,
  {forward}`Matrix.siegelTransvection_mul_siegelTransvection_neg_eq_one`, and
  {forward}`Matrix.siegelTransvection_mul_siegelTransvection_mul_neg_mul_neg_eq_unitaryTransvection`:
  the Heisenberg multiplication law, explicit right inverse $`S(u, -w, -c - \varepsilon B(w, w))`,
  and commutator identity $`\tau_{u, \varepsilon (B(w_2, w_1) - B(w_1, w_2))}`.
* {forward}`Matrix.mul_siegelTransvection`: the conjugation law
  $`g \cdot S(u, w, c) = S(g(u), g(w), c) \cdot g`.
* {forward}`Matrix.transpose_map_siegelTransvection_mul`,
  {forward}`Matrix.transpose_map_siegelTransvection_mul_mul`, and
  {forward}`Matrix.transpose_map_siegelTransvection_mul_mul_self`: $`\sigma(S(u, w, c))^T Q` and,
  when $`B(u, u) = B(u, w) = 0`, the isometry defect and the condition
  $`c + \varepsilon \sigma(c) + \varepsilon B(w, w) = 0` for $`S(u, w, c)` to preserve $`B`.
* {forward}`Matrix.siegelTransvection_mulVec_eq_self_of_mulVec_eq`: over a field, if $`S(u, w, c)`
  sends $`x` to $`y` with $`B(u, x) \ne 0`, it fixes every vector orthogonal to $`u`, $`x`, and
  $`y`.

## References

* D. E. Taylor, _The Geometry of the Classical Groups_ (1992), Chapters 10 and 11, especially
  §10.4 and §11.4 on Siegel transformations.
* L. C. Grove, _Classical Groups and Geometric Algebra_, Graduate Studies in Mathematics 39
  (2002), Chapter 11.
* M. Eichler, _Quadratische Formen und orthogonale Gruppen_, Springer (1952).
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- *The unitary Siegel transformation* (or Eichler transvection)
$`S(u, w, c) = 1 + (w + c u) (\sigma(u)^T Q) - \varepsilon u (\sigma(w)^T Q)` for the
{lean}`σ`-sesquilinear form $`B(x, y) = \sigma(x)^T Q y`. It acts by
$`v \mapsto v + B(u, v) (w + c u) - \varepsilon B(w, v) u`
({forward}`Matrix.siegelTransvection_mulVec`). -/
def siegelTransvection (Q : Matrix n n R) (σ : R →+* R) (ε : R) (u w : n → R) (c : R) :
    Matrix n n R :=
  1 + vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q) - ε • vecMulVec u ((σ ∘ w) ᵥ* Q)

variable {Q : Matrix n n R} {σ : R →+* R} {ε : R} {u : n → R}

theorem siegelTransvection_def (Q : Matrix n n R) (σ : R →+* R) (ε : R) (u w : n → R) (c : R) :
    Q.siegelTransvection σ ε u w c =
      1 + vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q) - ε • vecMulVec u ((σ ∘ w) ᵥ* Q) :=
  (rfl)

/-- For $`w = 0`, the Siegel transformation $`S(u, 0, c)` is the unitary transvection $`\tau_{u,c}`.
-/
@[simp]
theorem siegelTransvection_zero_eq_unitaryTransvection (c : R) :
    Q.siegelTransvection σ ε u 0 c = Q.unitaryTransvection σ u c := by
  simp [siegelTransvection_def, unitaryTransvection_def, smul_vecMulVec]

/-- Along the zero vector $`u = 0`, every Siegel transformation is the identity matrix. -/
@[simp]
theorem siegelTransvection_zero_left (w : n → R) (c : R) :
    Q.siegelTransvection σ ε 0 w c = 1 := by
  simp [siegelTransvection_def]

/-- The Siegel transformation $`S(u, w, c)` sends {lean}`v` to
$`v + B(u, v) (w + c u) - \varepsilon B(w, v) u`. -/
theorem siegelTransvection_mulVec (w : n → R) (c : R) (v : n → R) :
    Q.siegelTransvection σ ε u w c *ᵥ v =
      v + ((σ ∘ u) ⬝ᵥ (Q *ᵥ v)) • (w + c • u) - (ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ v))) • u := by
  simp [siegelTransvection_def, sub_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    dotProduct_mulVec, smul_smul]

/-- When $`B(u, u) = 0` and $`B(w, u) = 0`, the Siegel transformation $`S(u, w, c)` fixes {lean}`u`.
-/
theorem siegelTransvection_mulVec_self (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) {w : n → R}
    (hwu : (σ ∘ w) ⬝ᵥ (Q *ᵥ u) = 0) (c : R) :
    Q.siegelTransvection σ ε u w c *ᵥ u = u := by
  simp [siegelTransvection_mulVec, hu, hwu]

/-- Shifting {lean}`w` by $`a \cdot u` shifts the scalar parameter {lean}`c` by
$`a - \varepsilon \sigma(a)`. -/
theorem siegelTransvection_add_smul (w : n → R) (a c : R) :
    Q.siegelTransvection σ ε u (w + a • u) c =
      Q.siegelTransvection σ ε u w (c + a - ε * σ a) := by
  refine mulVec_injective (funext fun v ↦ ?_)
  rw [siegelTransvection_mulVec, siegelTransvection_mulVec, comp_add_dotProduct_mulVec,
    TauCeti.map_comp_smul, smul_dotProduct, smul_eq_mul]
  module

/-- For an involutive {lean}`σ`, rescaling {lean}`u` by {lean}`a` rescales {lean}`w` by $`\sigma(a)`
and the scalar parameter {lean}`c` by $`a \sigma(a)`:
$`S(a u, w, c) = S(u, \sigma(a) w, c a \sigma(a))`. -/
theorem siegelTransvection_smul_left (hσ : Function.Involutive σ) (a : R) (w : n → R) (c : R) :
    Q.siegelTransvection σ ε (a • u) w c =
      Q.siegelTransvection σ ε u (σ a • w) (c * a * σ a) := by
  refine mulVec_injective (funext fun v ↦ ?_)
  rw [siegelTransvection_mulVec, siegelTransvection_mulVec, TauCeti.map_comp_smul,
    TauCeti.map_comp_smul, hσ a, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  module

/-- *Two-factor product for an isotropic {lean}`u`.* When $`B(u, u) = 0`, the two rank-one
perturbations in $`S(u, w, c)` multiply to zero in the order
$`((w + c u) (\sigma(u)^T Q)) (u (\sigma(w)^T Q))`, so $`S(u, w, c)` factors as
$`(1 + (w + c u) (\sigma(u)^T Q)) (1 - \varepsilon u (\sigma(w)^T Q))`. -/
theorem siegelTransvection_eq_mul (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) (w : n → R) (c : R) :
    Q.siegelTransvection σ ε u w c =
      (1 + vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q)) *
        (1 - ε • vecMulVec u ((σ ∘ w) ᵥ* Q)) := by
  have hprod : vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q) * vecMulVec u ((σ ∘ w) ᵥ* Q) = 0 := by
    simp [vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, hu]
  rw [siegelTransvection_def, Matrix.add_mul, one_mul, Matrix.mul_sub, mul_one, mul_smul_comm,
    hprod, smul_zero, sub_zero]
  abel

/-- *A Siegel transformation along an isotropic {lean}`u` orthogonal to {lean}`w` has determinant
one.* -/
theorem det_siegelTransvection (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) {w : n → R}
    (huw : (σ ∘ u) ⬝ᵥ (Q *ᵥ w) = 0) (hwu : (σ ∘ w) ⬝ᵥ (Q *ᵥ u) = 0) (c : R) :
    (Q.siegelTransvection σ ε u w c).det = 1 := by
  have hd₁ : (1 + vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q)).det = 1 := by
    rw [← sub_neg_eq_add, ← neg_vecMulVec, TauCeti.det_one_sub_vecMulVec]
    simp [← dotProduct_mulVec, huw, hu]
  have hd₂ : (1 - ε • vecMulVec u ((σ ∘ w) ᵥ* Q)).det = 1 := by
    rw [← smul_vecMulVec, TauCeti.det_one_sub_vecMulVec]
    simp [← dotProduct_mulVec, hwu]
  rw [siegelTransvection_eq_mul hu, det_mul, hd₁, hd₂, mul_one]

/-- *The Heisenberg multiplication law.* If $`B(u, u) = 0`, $`B(u, w_2) = 0`, and $`B(w_1, u) = 0`,
then $`S(u, w_1, c_1) \cdot S(u, w_2, c_2) = S(u, w_1 + w_2, c_1 + c_2 - \varepsilon B(w_1, w_2))`.
-/
theorem siegelTransvection_mul_siegelTransvection (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0)
    {w₁ w₂ : n → R} (huw₂ : (σ ∘ u) ⬝ᵥ (Q *ᵥ w₂) = 0) (hw₁u : (σ ∘ w₁) ⬝ᵥ (Q *ᵥ u) = 0)
    (c₁ c₂ : R) :
    Q.siegelTransvection σ ε u w₁ c₁ * Q.siegelTransvection σ ε u w₂ c₂ =
      Q.siegelTransvection σ ε u (w₁ + w₂) (c₁ + c₂ - ε * ((σ ∘ w₁) ⬝ᵥ (Q *ᵥ w₂))) := by
  refine mulVec_injective (funext fun v ↦ ?_)
  rw [← mulVec_mulVec, siegelTransvection_mulVec w₂ c₂]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, siegelTransvection_mulVec_self hu hw₁u,
    siegelTransvection_mulVec, huw₂, comp_add_dotProduct_mulVec]
  module

/-- *Inverting a Siegel transformation.* If $`B(u, u) = B(u, w) = B(w, u) = 0`, then
$`S(u, -w, -c - \varepsilon B(w, w))` is a right inverse of $`S(u, w, c)`. -/
theorem siegelTransvection_mul_siegelTransvection_neg_eq_one (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0)
    {w : n → R} (huw : (σ ∘ u) ⬝ᵥ (Q *ᵥ w) = 0) (hwu : (σ ∘ w) ⬝ᵥ (Q *ᵥ u) = 0) (c : R) :
    Q.siegelTransvection σ ε u w c *
        Q.siegelTransvection σ ε u (-w) (-c - ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ w))) = 1 := by
  have huw' : (σ ∘ u) ⬝ᵥ (Q *ᵥ (-w)) = 0 := by simp [mulVec_neg, huw]
  rw [siegelTransvection_mul_siegelTransvection hu huw' hwu, add_neg_cancel,
    siegelTransvection_zero_eq_unitaryTransvection]
  convert unitaryTransvection_zero (Q := Q) (σ := σ) (v := u) using 2
  simp [mulVec_neg]
  ring

/-- *The Heisenberg commutator law.* If $`B(u, u) = 0` and {lean}`u` is orthogonal on both sides to
{lean}`w₁` and {lean}`w₂`, multiplying $`S(u, w_1, c_1) \cdot S(u, w_2, c_2)` by the explicit
inverses of the two factors yields the unitary transvection
$`\tau_{u, \varepsilon (B(w_2, w_1) - B(w_1, w_2))}`. -/
theorem siegelTransvection_mul_siegelTransvection_mul_neg_mul_neg_eq_unitaryTransvection
    (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) {w₁ w₂ : n → R}
    (huw₁ : (σ ∘ u) ⬝ᵥ (Q *ᵥ w₁) = 0) (hw₁u : (σ ∘ w₁) ⬝ᵥ (Q *ᵥ u) = 0)
    (huw₂ : (σ ∘ u) ⬝ᵥ (Q *ᵥ w₂) = 0) (hw₂u : (σ ∘ w₂) ⬝ᵥ (Q *ᵥ u) = 0) (c₁ c₂ : R) :
    Q.siegelTransvection σ ε u w₁ c₁ * Q.siegelTransvection σ ε u w₂ c₂ *
        Q.siegelTransvection σ ε u (-w₁) (-c₁ - ε * ((σ ∘ w₁) ⬝ᵥ (Q *ᵥ w₁))) *
        Q.siegelTransvection σ ε u (-w₂) (-c₂ - ε * ((σ ∘ w₂) ⬝ᵥ (Q *ᵥ w₂))) =
      Q.unitaryTransvection σ u
        (ε * ((σ ∘ w₂) ⬝ᵥ (Q *ᵥ w₁) - (σ ∘ w₁) ⬝ᵥ (Q *ᵥ w₂))) := by
  have huw₁' : (σ ∘ u) ⬝ᵥ (Q *ᵥ (-w₁)) = 0 := by simp [mulVec_neg, huw₁]
  have huw₂' : (σ ∘ u) ⬝ᵥ (Q *ᵥ (-w₂)) = 0 := by simp [mulVec_neg, huw₂]
  have hsum_u : (σ ∘ (w₁ + w₂)) ⬝ᵥ (Q *ᵥ u) = 0 := by
    rw [comp_add_dotProduct_mulVec, hw₁u, hw₂u, add_zero]
  have hw₁₂ : w₁ + w₂ + -w₁ = w₂ := by abel
  rw [siegelTransvection_mul_siegelTransvection hu huw₂ hw₁u,
    siegelTransvection_mul_siegelTransvection hu huw₁' hsum_u, hw₁₂,
    siegelTransvection_mul_siegelTransvection hu huw₂' hw₂u, add_neg_cancel,
    siegelTransvection_zero_eq_unitaryTransvection]
  congr 1
  simp only [comp_add_dotProduct_mulVec, mulVec_neg, dotProduct_neg]
  ring

/-- *The conjugation law.* A matrix {lean}`g` preserving the form, $`\sigma(g)^T Q g = Q`,
conjugates $`S(u, w, c)` to $`S(g(u), g(w), c)`: $`g \cdot S(u, w, c) = S(g(u), g(w), c) \cdot g`.
-/
theorem mul_siegelTransvection {g : Matrix n n R} (hg : (g.map σ)ᵀ * Q * g = Q) (w : n → R)
    (c : R) :
    g * Q.siegelTransvection σ ε u w c =
      Q.siegelTransvection σ ε (g *ᵥ u) (g *ᵥ w) c * g := by
  simp [siegelTransvection_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    mul_vecMulVec, vecMulVec_mul, mulVec_add, mulVec_smul, comp_mulVec_vecMul_vecMul hg]

/-- For an involutive {lean}`σ` and $`\sigma(Q)^T = \varepsilon Q`, left-multiplying {lean}`Q` by
the transposed conjugate of $`S(u, w, c)` gives
$`Q + \varepsilon (Q u) (\sigma(w + c u)^T Q) - (Q w) (\sigma(u)^T Q)`. -/
theorem transpose_map_siegelTransvection_mul (hσ : Function.Involutive σ)
    (hQ : (Q.map σ)ᵀ = ε • Q) (w : n → R) (c : R) :
    ((Q.siegelTransvection σ ε u w c).map σ)ᵀ * Q =
      Q + ε • vecMulVec (Q *ᵥ u) ((σ ∘ (w + c • u)) ᵥ* Q) -
        vecMulVec (Q *ᵥ w) ((σ ∘ u) ᵥ* Q) := by
  have hS : (Q.siegelTransvection σ ε u w c).map σ =
      1 + (vecMulVec (w + c • u) ((σ ∘ u) ᵥ* Q)).map σ -
        σ ε • (vecMulVec u ((σ ∘ w) ᵥ* Q)).map σ := by
    ext i j
    by_cases hij : i = j <;> simp [siegelTransvection_def, hij]
  rw [hS]
  simp only [transpose_sub, transpose_add, transpose_one, transpose_smul,
    transpose_map_vecMulVec_vecMul hσ hQ, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    smul_mul_assoc, vecMulVec_mul, smul_smul, ← smul_vecMulVec (σ ε * ε), ← smul_mulVec,
    map_mul_self_smul_eq_self hσ hQ]

/-- *The isometry defect of a Siegel transformation.* Let {lean}`σ` be an involution, let the Gram
matrix satisfy $`\sigma(Q)^T = \varepsilon Q`, and let $`B(u, u) = B(u, w) = 0`. Then
$`\sigma(S(u, w, c))^T Q S(u, w, c) = Q + (c + \varepsilon \sigma(c) + \varepsilon B(w, w)) (Q u) (\sigma(u)^T Q)`.
-/
theorem transpose_map_siegelTransvection_mul_mul (hσ : Function.Involutive σ)
    (hQ : (Q.map σ)ᵀ = ε • Q) (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) {w : n → R}
    (huw : (σ ∘ u) ⬝ᵥ (Q *ᵥ w) = 0) (c : R) :
    ((Q.siegelTransvection σ ε u w c).map σ)ᵀ * Q * Q.siegelTransvection σ ε u w c =
      Q + (c + ε * σ c + ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ w))) • vecMulVec (Q *ᵥ u) ((σ ∘ u) ᵥ* Q) := by
  have hwu : (σ ∘ w) ⬝ᵥ (Q *ᵥ u) = 0 := (comp_dotProduct_mulVec_eq_zero_comm hσ hQ).mp huw
  -- Compare both sides on an arbitrary column vector `v`.
  refine mulVec_injective (funext fun v ↦ ?_)
  set Sv := Q.siegelTransvection σ ε u w c *ᵥ v with hSv
  have hSv_def :
      Sv = v + ((σ ∘ u) ⬝ᵥ (Q *ᵥ v)) • (w + c • u) - (ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ v))) • u :=
    siegelTransvection_mulVec w c v
  have huSv : (σ ∘ u) ⬝ᵥ (Q *ᵥ Sv) = (σ ∘ u) ⬝ᵥ (Q *ᵥ v) := by
    simp [hSv_def, mulVec_sub, mulVec_add, mulVec_smul, huw, hu]
  have hzSv : (σ ∘ (w + c • u)) ⬝ᵥ (Q *ᵥ Sv) =
      (σ ∘ w) ⬝ᵥ (Q *ᵥ v) + σ c * ((σ ∘ u) ⬝ᵥ (Q *ᵥ v)) +
        ((σ ∘ u) ⬝ᵥ (Q *ᵥ v)) * ((σ ∘ w) ⬝ᵥ (Q *ᵥ w)) := by
    simp only [hSv_def, comp_add_dotProduct_mulVec, TauCeti.map_comp_smul, smul_dotProduct,
      mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, huw, hwu, hu, mul_zero, add_zero, sub_zero]
  rw [← mulVec_mulVec, ← hSv, transpose_map_siegelTransvection_mul hσ hQ]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    ← dotProduct_mulVec, huSv, hzSv]
  rw [hSv_def]
  simp only [mulVec_sub, mulVec_add, mulVec_smul]
  module

/-- *Admissible Siegel transformations are isometries.* Let {lean}`σ` be an involution, let the Gram
matrix satisfy $`\sigma(Q)^T = \varepsilon Q`, and let $`B(u, u) = B(u, w) = 0`. If
$`c + \varepsilon \sigma(c) + \varepsilon B(w, w) = 0`, then $`S(u, w, c)` preserves the form:
$`\sigma(S(u, w, c))^T Q S(u, w, c) = Q`. -/
theorem transpose_map_siegelTransvection_mul_mul_self (hσ : Function.Involutive σ)
    (hQ : (Q.map σ)ᵀ = ε • Q) (hu : (σ ∘ u) ⬝ᵥ (Q *ᵥ u) = 0) {w : n → R}
    (huw : (σ ∘ u) ⬝ᵥ (Q *ᵥ w) = 0) {c : R}
    (hc : c + ε * σ c + ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ w)) = 0) :
    ((Q.siegelTransvection σ ε u w c).map σ)ᵀ * Q * Q.siegelTransvection σ ε u w c = Q := by
  rw [transpose_map_siegelTransvection_mul_mul hσ hQ hu huw, hc, zero_smul, add_zero]

section Field

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {Q : Matrix n n K} {σ : K →+* K}
  {ε : K}

/-- If a Siegel transformation $`S(u, w, c)` sends {lean}`x` to {lean}`y` with $`B(u, x) \ne 0`,
then it fixes every vector {lean}`z` orthogonal to {lean}`u`, {lean}`x`, and {lean}`y`. -/
theorem siegelTransvection_mulVec_eq_self_of_mulVec_eq {u w x y z : n → K} {c : K}
    (hux : (σ ∘ u) ⬝ᵥ (Q *ᵥ x) ≠ 0) (hgx : Q.siegelTransvection σ ε u w c *ᵥ x = y)
    (huz : (σ ∘ u) ⬝ᵥ (Q *ᵥ z) = 0) (hxz : (σ ∘ x) ⬝ᵥ (Q *ᵥ z) = 0)
    (hyz : (σ ∘ y) ⬝ᵥ (Q *ᵥ z) = 0) :
    Q.siegelTransvection σ ε u w c *ᵥ z = z := by
  have hbw : ((σ ∘ u) ⬝ᵥ (Q *ᵥ x)) • w =
      y - x + (ε * ((σ ∘ w) ⬝ᵥ (Q *ᵥ x)) - c * ((σ ∘ u) ⬝ᵥ (Q *ᵥ x))) • u := by
    rw [← hgx, siegelTransvection_mulVec]
    module
  have hpair := congrArg (fun t ↦ (σ ∘ t) ⬝ᵥ (Q *ᵥ z)) hbw
  simp only [TauCeti.map_comp_smul, map_comp_add, map_comp_sub, smul_dotProduct, add_dotProduct,
    sub_dotProduct, smul_eq_mul, huz, hxz, hyz, mul_zero, sub_zero, add_zero] at hpair
  have hwz : (σ ∘ w) ⬝ᵥ (Q *ᵥ z) = 0 :=
    (mul_eq_zero.mp hpair).resolve_left ((map_ne_zero σ).mpr hux)
  simp [siegelTransvection_mulVec, huz, hwz]

end Field

end Matrix

end
