/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary transvections

Let $`\sigma` be a ring endomorphism of a commutative semiring $`R` and $`Q` a square matrix over
$`R`, and write $`B(x, y) = \sigma(x)^T Q y` for the $`\sigma`-sesquilinear form with Gram matrix
$`Q`, semilinear in its first argument. A matrix $`g` preserves $`B` exactly when
$`\sigma(g)^T Q g = Q`. For a vector $`v` and a scalar $`a`, the *unitary transvection*

```
τ_{v,a} : x ↦ x + a B(v, x) v,        τ_{v,a} = 1 + a v (σ(v)ᵀ Q)
```

is {forward_lean}`Matrix.unitaryTransvection Q σ v a`. When $`v` is isotropic, $`B(v, v) = 0`,
the map $`a \mapsto \tau_{v,a}` turns addition into multiplication, and over a commutative ring
$`\tau_{v,a}` has determinant one. When moreover $`\sigma` is an involution, the Gram matrix
satisfies $`\sigma(Q)^T = \varepsilon Q`, so that $`B` is $`\varepsilon`-Hermitian, and
$`a + \varepsilon \sigma(a) = 0`, the transvection preserves $`B`. A matrix $`g` preserving $`B`
conjugates $`\tau_{v,a}` to $`\tau_{g v,a}`. That such a $`g` preserves the values of $`B`, and that
$`B` is then $`\varepsilon`-Hermitian, are {name}`Matrix.comp_mulVec_dotProduct_mulVec_mulVec` and
{name}`Matrix.apply_comp_dotProduct_mulVec` in
{module}`TauCeti.LinearAlgebra.Matrix.SesquilinearForm`.

For $`\sigma` the involution $`x \mapsto x^q` of the field with $`q^2` elements and $`B` Hermitian,
these are the transvections of the finite special unitary group $`\operatorname{SU}_n(q)`. The
transvections along a fixed isotropic vector form an abelian subgroup, and the conjugation law
permutes these subgroups like the isotropic vectors, which is the shape of an Iwasawa structure for
the action of the unitary group on the isotropic points of projective space. The special isometry
group of $`B` and these transvection groups, indexed by the isotropic points, are in
{module -checked}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Transvection`.

## Main definitions

* {forward}`Matrix.unitaryTransvection`: the matrix $`1 + a v (\sigma(v)^T Q)`.

## Main results

* {forward}`Matrix.unitaryTransvection_mulVec`: the action $`x \mapsto x + a B(v, x) v`; as a linear
  map $`\tau_{v,a}` is Mathlib's {name}`LinearMap.transvection`
  ({forward}`Matrix.toLin'_unitaryTransvection`).
* {forward}`Matrix.unitaryTransvection_mul_unitaryTransvection_eq`: the product formula
  $`\tau_{v,a} \tau_{v,b} = \tau_{v, a + b + a b B(v, v)}`, which for isotropic $`v` is
  $`\tau_{v,a} \tau_{v,b} = \tau_{v,a+b}`
  ({forward}`Matrix.unitaryTransvection_mul_unitaryTransvection`).
* {forward}`Matrix.det_unitaryTransvection_eq` and {forward}`Matrix.det_unitaryTransvection`: the
  determinant $`1 + a B(v, v)`, which is $`1` when $`v` is isotropic.
* {forward}`Matrix.unitaryTransvection_smul`: rescaling the vector,
  $`\tau_{c v,a} = \tau_{v, a c \sigma(c)}`.
* {forward}`Matrix.map_unitaryTransvection`: entrywise change of scalars along a ring homomorphism
  intertwining the two involutions.
* {forward}`Matrix.mul_unitaryTransvection`: the conjugation law $`g \tau_{v,a} = \tau_{g v,a} g`
  for $`g` preserving $`B`.
* {forward}`Matrix.transpose_map_unitaryTransvection_mul_mul`: the isometry defect
  $`\sigma(\tau_{v,a})^T Q \tau_{v,a} - Q = (a + \varepsilon \sigma(a) + \varepsilon a \sigma(a) B(v, v)) (Q v) (\sigma(v)^T Q)`
  for the $`\varepsilon`-Hermitian form $`B`, giving isometries when the coefficient vanishes
  ({forward}`Matrix.transpose_map_unitaryTransvection_mul_mul_self_of_eq_zero`,
  {forward}`Matrix.transpose_map_unitaryTransvection_mul_mul_self`).
* {forward}`Matrix.star_unitaryTransvection_mul_mul_self_of_eq_zero` and
  {forward}`Matrix.unitaryTransvection_mul_unitaryTransvection_star_param_eq_one_of_eq_zero`: for
  $`\sigma = \operatorname{starRingEnd}(R)` and a Hermitian Gram matrix $`A`, $`\tau_{v,a}`
  preserves the form and is inverted by $`\tau_{v,\operatorname{star}(a)}` when
  $`a + \operatorname{star}(a) + a \operatorname{star}(a) B(v, v) = 0`.
* {forward}`Matrix.conjTranspose_unitaryTransvection_mul_mul_of_isotropic`: for Hermitian $`A` and
  isotropic $`v`,
  $`(\tau_{v,a})^H A \tau_{v,a} = A + (a + \operatorname{star}(a)) (A \operatorname{vecMulVec}(v, \operatorname{star}(v)) A)`.
* {forward}`Matrix.conjTranspose_unitaryTransvection_mul_mul_eq_iff`: for Hermitian $`A` over a
  commutative ring with no zero divisors and isotropic $`v` with $`A v \neq 0`,
  $`(\tau_{v,a})^H A \tau_{v,a} = A \iff a + \operatorname{star}(a) = 0`.
* {forward}`Matrix.unitaryTransvection_mulVec_of_dotProduct_eq_zero` and
  {forward}`Matrix.unitaryTransvection_sub_mulVec_eq`: $`\tau_{v,a}` fixes every $`x` with
  $`B(v, x) = 0`, and if $`a B(x - y, y) = 1`, then $`\tau_{x - y,a}` sends $`y` to $`x`.
* {forward}`Matrix.exists_eq_unitaryTransvection_smul_iff`: over a field, the transvections along a
  nonzero multiple of $`v` are those along $`v`.

## References

* D. E. Taylor, _The Geometry of the Classical Groups_ (1992), the chapter on unitary groups.
* L. C. Grove, _Classical Groups and Geometric Algebra_, Graduate Studies in Mathematics 39
  (2002), the chapters on unitary groups.
-/

public section

namespace Matrix

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- *The unitary transvection* $`\tau_{v,a} = 1 + a v (\sigma(v)^T Q)` along the vector {lean}`v`,
for the {lean}`σ`-sesquilinear form $`B(x, y) = \sigma(x)^T Q y`. It acts by
$`x \mapsto x + a B(v, x) v` ({forward}`Matrix.unitaryTransvection_mulVec`). -/
def unitaryTransvection (Q : Matrix n n R) (σ : R →+* R) (v : n → R) (a : R) : Matrix n n R :=
  1 + a • vecMulVec v ((σ ∘ v) ᵥ* Q)

variable {Q : Matrix n n R} {σ : R →+* R} {v : n → R}

theorem unitaryTransvection_def (Q : Matrix n n R) (σ : R →+* R) (v : n → R) (a : R) :
    Q.unitaryTransvection σ v a = 1 + a • vecMulVec v ((σ ∘ v) ᵥ* Q) :=
  (rfl)

@[simp]
theorem unitaryTransvection_zero : Q.unitaryTransvection σ v 0 = 1 := by
  rw [unitaryTransvection_def, zero_smul, add_zero]

/-- Along the zero vector $`v = 0`, every unitary transvection is the identity matrix. -/
@[simp]
theorem unitaryTransvection_zero_left (a : R) : Q.unitaryTransvection σ 0 a = 1 := by
  rw [unitaryTransvection_def, zero_vecMulVec, smul_zero, add_zero]

/-- The unitary transvection $`\tau_{v,a}` sends {lean}`x` to $`x + a B(v, x) v`. -/
theorem unitaryTransvection_mulVec (a : R) (x : n → R) :
    Q.unitaryTransvection σ v a *ᵥ x = x + (a * ((σ ∘ v) ⬝ᵥ (Q *ᵥ x))) • v := by
  rw [unitaryTransvection_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, ← dotProduct_mulVec, smul_smul]

/-- A transvection fixes vectors orthogonal to its direction for the sesquilinear form. -/
theorem unitaryTransvection_mulVec_of_dotProduct_eq_zero (a : R) {x : n → R}
    (hx : (σ ∘ v) ⬝ᵥ Q *ᵥ x = 0) : Q.unitaryTransvection σ v a *ᵥ x = x := by
  simp [unitaryTransvection_mulVec, hx]

/-- As a linear map, the unitary transvection $`\tau_{v,a}` is Mathlib's transvection
$`x \mapsto x + f x \cdot v` for the linear form $`f = a B(v, \cdot)`. -/
theorem toLin'_unitaryTransvection (a : R) :
    toLin' (Q.unitaryTransvection σ v a) = LinearMap.transvection (a • toBilin' Q (σ ∘ v)) v := by
  refine LinearMap.ext fun x ↦ ?_
  rw [toLin'_apply', mulVecLin_apply, unitaryTransvection_mulVec, LinearMap.transvection.apply,
    LinearMap.smul_apply, toBilin'_apply', smul_eq_mul]

/-- *The product of two transvections or quasi-reflections along the same vector*:
$`\tau_{v,a} \tau_{v,b} = \tau_{v, a + b + a b B(v, v)}`. -/
theorem unitaryTransvection_mul_unitaryTransvection_eq (a b : R) :
    Q.unitaryTransvection σ v a * Q.unitaryTransvection σ v b =
      Q.unitaryTransvection σ v (a + b + a * b * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v))) := by
  apply toLin'.injective
  have h (r : R) : LinearMap.transvection (r • toBilin' Q (σ ∘ v)) v =
      LinearMap.transvection (toBilin' Q (σ ∘ v)) (r • v) := by
    ext x
    simp [LinearMap.transvection.apply, mul_smul, mul_comm, mul_assoc]
  have hc : a + b + b * toBilin' Q (σ ∘ v) v * a = a + b + a * b * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) := by
    rw [toBilin'_apply']
    ring
  rw [toLin'_apply', mulVecLin_mul, ← toLin'_apply', ← toLin'_apply']
  simp only [toLin'_unitaryTransvection, h]
  rw [LinearMap.transvection.comp_smul_smul, hc]

/-- *The parameter of a transvection along an isotropic vector is additive.* If $`B(v, v) = 0`, then
$`\tau_{v,a} \tau_{v,b} = \tau_{v,a+b}`, so $`a \mapsto \tau_{v,a}` turns addition into
multiplication. Over a commutative ring, where $`\tau_{v,-a}` inverts $`\tau_{v,a}`, these
transvections form a one-parameter group. -/
theorem unitaryTransvection_mul_unitaryTransvection (hv : (σ ∘ v) ⬝ᵥ (Q *ᵥ v) = 0) (a b : R) :
    Q.unitaryTransvection σ v a * Q.unitaryTransvection σ v b =
      Q.unitaryTransvection σ v (a + b) := by
  rw [unitaryTransvection_mul_unitaryTransvection_eq, hv, mul_zero, add_zero]

/-- Rescaling the vector of a unitary transvection rescales its parameter by the norm of the
scalar: $`\tau_{c v,a} = \tau_{v, a c \sigma(c)}`. -/
theorem unitaryTransvection_smul (c a : R) :
    Q.unitaryTransvection σ (c • v) a = Q.unitaryTransvection σ v (a * c * σ c) := by
  rw [unitaryTransvection_def, unitaryTransvection_def, TauCeti.map_comp_smul, smul_vecMul,
    smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, mul_assoc]

/-- Entrywise change of scalars along a ring homomorphism {lean}`f : R →+* S` intertwining {lean}`σ`
and {lean}`τ` sends $`\tau_{v,a}` to the unitary transvection for {lean}`Q.map f`, $`f \circ v`, and
{lean}`f a`. -/
theorem map_unitaryTransvection {S : Type*} [CommSemiring S] (f : R →+* S) {τ : S →+* S}
    (hστ : ∀ x, f (σ x) = τ (f x)) (a : R) :
    (Q.unitaryTransvection σ v a).map f =
      (Q.map f).unitaryTransvection τ (f ∘ v) (f a) := by
  ext i j
  simp [unitaryTransvection_def, Matrix.one_apply, vecMulVec_apply, vecMul, dotProduct,
    map_sum, hστ]

/-- *The conjugation law.* A matrix {lean}`g` preserving the form, $`\sigma(g)^T Q g = Q`, carries
the transvection $`\tau_{v,a}` to $`\tau_{g v,a}`: $`g \tau_{v,a} = \tau_{g v,a} g`. -/
theorem mul_unitaryTransvection {g : Matrix n n R} (hg : (g.map σ)ᵀ * Q * g = Q) (a : R) :
    g * Q.unitaryTransvection σ v a = Q.unitaryTransvection σ (g *ᵥ v) a * g := by
  rw [unitaryTransvection_def, unitaryTransvection_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul,
    comp_mulVec_vecMul_vecMul hg]

/-- *The isometry defect of a unitary transvection or quasi-reflection.* Let {lean}`σ` be an
involution and let the Gram matrix satisfy $`\sigma(Q)^T = \varepsilon Q`. Then
$`\sigma(\tau_{v,a})^T Q \tau_{v,a} = Q + (a + \varepsilon \sigma(a) + \varepsilon a \sigma(a) B(v, v)) (Q v) (\sigma(v)^T Q)`.
-/
theorem transpose_map_unitaryTransvection_mul_mul (hσ : Function.Involutive σ) {ε : R}
    (hQ : (Q.map σ)ᵀ = ε • Q) (a : R) :
    ((Q.unitaryTransvection σ v a).map σ)ᵀ * Q * Q.unitaryTransvection σ v a =
      Q + (a + ε * σ a + ε * a * σ a * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v))) •
        vecMulVec (Q *ᵥ v) ((σ ∘ v) ᵥ* Q) := by
  set w := (σ ∘ v) ᵥ* Q with hw
  have hτ : (Q.unitaryTransvection σ v a).map σ = 1 + σ a • (vecMulVec v w).map σ := by
    ext i j; by_cases hij : i = j <;> simp [unitaryTransvection_def, hw, hij]
  have h₁ : vecMulVec (Q *ᵥ v) (σ ∘ v) * Q = vecMulVec (Q *ᵥ v) w := vecMulVec_mul _ _ _
  have h₂ : Q * vecMulVec v w = vecMulVec (Q *ᵥ v) w := mul_vecMulVec _ _ _
  have h₃ : vecMulVec (Q *ᵥ v) w * vecMulVec v w = ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) • vecMulVec (Q *ᵥ v) w :=
    by rw [vecMulVec_mul_vecMulVec, hw, ← dotProduct_mulVec, vecMulVec_smul]
  rw [hτ, transpose_add, transpose_one, transpose_smul, transpose_map_vecMulVec_vecMul hσ hQ v v,
    unitaryTransvection_def, ← hw]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
    mul_smul_comm, h₁, h₂, h₃, smul_add, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul]; congr 2; ring

/-- *Unitary quasi-reflections are isometries.* If {lean}`σ` is an involution,
$`\sigma(Q)^T = \varepsilon Q`, and
$`a + \varepsilon \sigma(a) + \varepsilon a \sigma(a) B(v, v) = 0`, then $`\tau_{v,a}` preserves the
form. -/
theorem transpose_map_unitaryTransvection_mul_mul_self_of_eq_zero (hσ : Function.Involutive σ)
    {ε : R} (hQ : (Q.map σ)ᵀ = ε • Q) {a : R}
    (ha : a + ε * σ a + ε * a * σ a * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) = 0) :
    ((Q.unitaryTransvection σ v a).map σ)ᵀ * Q * Q.unitaryTransvection σ v a = Q := by
  rw [transpose_map_unitaryTransvection_mul_mul hσ hQ, ha, zero_smul, add_zero]

/-- *Unitary transvections are isometries.* Let {lean}`σ` be an involution, let the Gram matrix
satisfy $`\sigma(Q)^T = \varepsilon Q`, so that $`\sigma(B(x, y)) = \varepsilon B(y, x)`, and let
{lean}`v` be isotropic. If $`a + \varepsilon \sigma(a) = 0`, then $`\tau_{v,a}` preserves the form:
$`\sigma(\tau_{v,a})^T Q \tau_{v,a} = Q`. -/
theorem transpose_map_unitaryTransvection_mul_mul_self (hσ : Function.Involutive σ) {ε : R}
    (hQ : (Q.map σ)ᵀ = ε • Q) (hv : (σ ∘ v) ⬝ᵥ (Q *ᵥ v) = 0) {a : R} (ha : a + ε * σ a = 0) :
    ((Q.unitaryTransvection σ v a).map σ)ᵀ * Q * Q.unitaryTransvection σ v a = Q :=
  transpose_map_unitaryTransvection_mul_mul_self_of_eq_zero hσ hQ (by simp [hv, ha])

section StarRing

variable [StarRing R] {A : Matrix n n R} {a : R}

/-- Entrywise change of scalars along a star-compatible ring homomorphism {lean}`f : R →+* S` sends
$`\tau_{v,a}` for {lean}`starRingEnd R` to $`\tau_{f \circ v, f a}` for {lean}`starRingEnd S`. -/
theorem map_unitaryTransvection_starRingEnd {S : Type*} [CommSemiring S] [StarRing S]
    (f : R →+* S) (hf : ∀ x, f (star x) = star (f x)) (a : R) :
    (A.unitaryTransvection (starRingEnd R) v a).map f =
      (A.map f).unitaryTransvection (starRingEnd S) (f ∘ v) (f a) :=
  map_unitaryTransvection f (fun x ↦ by simpa only [starRingEnd_apply] using hf x) a

/-- *Admissible unitary transvections preserve a Hermitian form.* For Hermitian {lean}`A`, the
unitary transvection $`\tau_{v,a} = 1 + a \cdot v (\operatorname{star}(v) A)` satisfies
$`\operatorname{star}(\tau_{v,a}) \cdot A \cdot \tau_{v,a} = A` when
$`a + \operatorname{star}(a) + a \cdot \operatorname{star}(a) \cdot \langle v, v\rangle = 0`, where
$`\langle x, y\rangle = \operatorname{star}(x) \cdot A y`. This is
{name}`Matrix.transpose_map_unitaryTransvection_mul_mul_self_of_eq_zero` for
$`\sigma = \operatorname{starRingEnd}(R)` and $`\varepsilon = 1`. -/
theorem star_unitaryTransvection_mul_mul_self_of_eq_zero (hA : A.IsHermitian)
    (ha : a + star a + a * star a * (star v ⬝ᵥ A *ᵥ v) = 0) :
    star (A.unitaryTransvection (starRingEnd R) v a) * A *
      A.unitaryTransvection (starRingEnd R) v a = A := by
  have h := transpose_map_unitaryTransvection_mul_mul_self_of_eq_zero (v := v) (a := a)
    starRingEnd_self_apply (by rw [one_smul, transpose_map_starRingEnd, hA.eq])
    (by rwa [one_mul, one_mul, TauCeti.starRingEnd_comp_eq_star, starRingEnd_apply])
  rwa [transpose_map_starRingEnd, ← star_eq_conjTranspose] at h

/-- For
$`a + \operatorname{star}(a) + a \cdot \operatorname{star}(a) \cdot \langle v, v\rangle = 0`, the
unitary transvection $`\tau_{v,\operatorname{star}(a)}` is a right inverse of $`\tau_{v,a}`. -/
theorem unitaryTransvection_mul_unitaryTransvection_star_param_eq_one_of_eq_zero
    (ha : a + star a + a * star a * (star v ⬝ᵥ A *ᵥ v) = 0) :
    A.unitaryTransvection (starRingEnd R) v a * A.unitaryTransvection (starRingEnd R) v (star a) =
      1 := by
  rw [unitaryTransvection_mul_unitaryTransvection_eq, TauCeti.starRingEnd_comp_eq_star, ha,
    unitaryTransvection_zero]

/-- *Gram matrix of an isotropic unitary transvection* for a Hermitian form {lean}`A`:
$`(\tau_{v,a})^H A \tau_{v,a} = A + (a + \operatorname{star}(a)) (A \operatorname{vecMulVec}(v, \operatorname{star}(v)) A)`.
-/
theorem conjTranspose_unitaryTransvection_mul_mul_of_isotropic (hA : A.IsHermitian)
    (hv : star v ⬝ᵥ A *ᵥ v = 0) (a : R) :
    (A.unitaryTransvection (starRingEnd R) v a)ᴴ * A *
        A.unitaryTransvection (starRingEnd R) v a =
      A + (a + star a) • (A * vecMulVec v (star v) * A) := by
  have h := transpose_map_unitaryTransvection_mul_mul (v := v) (Q := A)
    (σ := starRingEnd R) starRingEnd_self_apply
    (by rw [one_smul, transpose_map_starRingEnd, hA.eq]) a
  have hrank : vecMulVec (A *ᵥ v) (star v ᵥ* A) = A * vecMulVec v (star v) * A := by
    rw [← mul_vecMulVec, ← vecMulVec_mul, Matrix.mul_assoc]
  simpa only [transpose_map_starRingEnd, TauCeti.starRingEnd_comp_eq_star, one_mul,
    starRingEnd_apply, hrank, hv, mul_zero, add_zero] using h

end StarRing

section CommRing

variable {R : Type*} [CommRing R] {Q : Matrix n n R} {σ : R →+* R} {v : n → R}

/-- *Unitarity criterion for an isotropic transvection.* If {lean}`A` is a Hermitian matrix over a
commutative ring with no zero divisors and {lean}`v` is isotropic for {lean}`A` with
{lean}`A *ᵥ v ≠ 0`, then the unitary transvection $`\tau_{v,a}` preserves {lean}`A` if and only if
{lean}`a + star a = 0`. -/
theorem conjTranspose_unitaryTransvection_mul_mul_eq_iff
    [NoZeroDivisors R] [StarRing R] {A : Matrix n n R} {v : n → R} {a : R}
    (hA : A.IsHermitian) (hAv : A *ᵥ v ≠ 0) (hv_iso : star v ⬝ᵥ A *ᵥ v = 0) :
    (A.unitaryTransvection (starRingEnd R) v a)ᴴ * A *
        A.unitaryTransvection (starRingEnd R) v a = A ↔ a + star a = 0 := by
  rw [conjTranspose_unitaryTransvection_mul_mul_of_isotropic hA hv_iso]
  refine ⟨fun hunit ↦ ?_, fun ha ↦ by rw [ha, zero_smul, add_zero]⟩
  have hsmul : (a + star a) • (A * vecMulVec v (star v) * A) = 0 := by
    simpa using sub_eq_zero.mpr hunit
  have hrank : vecMulVec (A *ᵥ v) (star (A *ᵥ v)) = A * vecMulVec v (star v) * A := by
    rw [Matrix.star_mulVec, hA.eq, ← mul_vecMulVec, ← vecMulVec_mul, Matrix.mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAv
  have hentry : (a + star a) * ((A *ᵥ v) i * star ((A *ᵥ v) i)) = 0 := by
    simpa [← hrank, Matrix.vecMulVec_apply] using congrArg (fun M ↦ M i i) hsmul
  exact (mul_eq_zero.mp hentry).resolve_right (mul_ne_zero hi (star_ne_zero.mpr hi))

/-- A transvection along $`x - y` sends {lean}`y` to {lean}`x` when its action coefficient is one.
-/
theorem unitaryTransvection_sub_mulVec_eq {x y : n → R} {a : R}
    (hxy : a * ((σ ∘ (x - y)) ⬝ᵥ Q *ᵥ y) = 1) :
    Q.unitaryTransvection σ (x - y) a *ᵥ y = x := by
  simp only [unitaryTransvection_mulVec, hxy, one_smul, add_sub_cancel]

/-- *Determinant of a unitary transvection or quasi-reflection*:
$`\det(\tau_{v,a}) = 1 + a B(v, v)`. -/
theorem det_unitaryTransvection_eq (a : R) :
    (Q.unitaryTransvection σ v a).det = 1 + a * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) := by
  rw [unitaryTransvection_def, TauCeti.det_one_add_smul_vecMulVec, ← dotProduct_mulVec]

/-- *An isotropic transvection has determinant one.* -/
theorem det_unitaryTransvection (hv : (σ ∘ v) ⬝ᵥ (Q *ᵥ v) = 0) (a : R) :
    (Q.unitaryTransvection σ v a).det = 1 := by
  rw [det_unitaryTransvection_eq, hv, mul_zero, add_zero]

end CommRing

/-- The rank-one update $`1 + (z - 1) v v^H` is unitary when {lean}`v` has Hermitian square one
and {lean}`z` is a unitary scalar. -/
theorem one_add_smul_vecMulVec_star_mem_unitaryGroup {S : Type*} [CommRing S] [StarRing S]
    (v : n → S) (hv : star v ⬝ᵥ v = 1) (z : unitary S) :
    1 + ((z : S) - 1) • vecMulVec v (star v) ∈ unitaryGroup n S := by
  rw [mem_unitaryGroup_iff']
  have h : (z : S) - 1 + star ((z : S) - 1) +
      ((z : S) - 1) * star ((z : S) - 1) * (star v ⬝ᵥ (1 : Matrix n n S) *ᵥ v) = 0 := by
    simp only [one_mulVec, hv, mul_one, star_sub, star_one]
    linear_combination Unitary.mul_star_self_of_mem z.property
  simpa only [unitaryTransvection_def, Matrix.mul_one, TauCeti.starRingEnd_comp_eq_star,
    vecMul_one] using star_unitaryTransvection_mul_mul_self_of_eq_zero isHermitian_one h

section Field

variable {K : Type*} [Field K] {Q : Matrix n n K} {σ : K →+* K}

/-- Along a nonzero multiple {lean}`c • v` of {lean}`v`, the unitary transvections are those along
{lean}`v`. -/
theorem exists_eq_unitaryTransvection_smul_iff {c : K} (hc : c ≠ 0) (v : n → K)
    (M : Matrix n n K) :
    (∃ a, M = Q.unitaryTransvection σ (c • v) a) ↔ ∃ a, M = Q.unitaryTransvection σ v a := by
  have hσc : σ c ≠ 0 := (map_ne_zero σ).mpr hc
  simp_rw [unitaryTransvection_smul]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a / (c * σ c), ?_⟩⟩
  rw [ha]
  congr 1
  field_simp

end Field

end Matrix

end
