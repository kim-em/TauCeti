/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinates $`(\omega, \mu)` of the group $`U^0` of the split form

Let $`R` be a commutative ring with involution, and let {name}`TauCeti.besselU0` ϱ T be the group of
isometries of the split form {name}`TauCeti.splitGram` ϱ T (basis $`e_a`, $`x_i`, $`z`, $`e^*_a`)
that are block unitriangular for the levels and fix the frame $`(e_0, \ldots, e_{\varrho-1}, z)`.
For a matrix $`u` set $`\omega_{ib} = -u(x_i, e^*_b)` ({forward}`Matrix.besselOmega`) and
$`\mu_{ab} = -u(e_a, e^*_b)` ({forward}`Matrix.besselMu`).

For a frame-fixing isometry $`u` the entry of $`u` at $`(e^*_c, e^*_b)` is $`\delta_{cb}`
({name}`TauCeti.apply_eStar_of_mem_frameFixingSubgroup`). For the middle Gram matrix
$`T = \operatorname{diag}(1_{\kappa}, -N)` its entry at $`(z, e^*_b)` is $`0` when $`N` is not a
zero divisor ({name}`TauCeti.apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup`). In that case the
whole column of $`u` at $`e^*_b` is

$`u e^*_b = e^*_b - \sum_i \omega_{ib} x_i - \sum_a \mu_{ab} e_a`.

For $`u \in U^0` and $`T = \operatorname{diag}(1_{\kappa}, -N)` the column of $`u` at $`x_i` is
$`x_i + \sum_a \operatorname{star}(\omega_{ia}) e_a`. For any $`T`, $`u \in U` and $`v` fixing the
frame, $`\omega(uv) = \omega(u) + \omega(v)`. For $`u \in U^0`, $`v` fixing the frame and
$`T = \operatorname{diag}(1_{\kappa}, -N)`,
$`\mu(uv) = \mu(u) + \mu(v) + \omega(u)^{\mathsf{H}} \omega(v)`; together these are the composition
law of $`U^0`.

Moreover $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`, $`\omega(u^{-1}) = -\omega(u)` and
$`\mu(u^{-1}) = \mu(u)^{\mathsf{H}}`. All of these are entries of the identity
$`u^{\mathsf{H}} (G u) = G` for $`G` the split Gram matrix, mostly read off at the columns of the
frame.

## Main definitions

* {forward_lean}`Matrix.besselOmega u`, {forward_lean}`Matrix.besselMu u`: the coordinates $`\omega`
  and $`\mu` of a matrix $`u` on the basis of the split form.
* {forward}`Matrix.besselEichler` ω μ: the *Eichler matrix* of $`(\omega, \mu)`, which fixes the
  frame and sends $`x_i \mapsto x_i + \sum_a \operatorname{star}(\omega_{ia}) e_a` and
  $`e^*_b \mapsto e^*_b - \sum_i \omega_{ib} x_i - \sum_a \mu_{ab} e_a`.
* {forward}`TauCeti.besselEichlerParams` R ϱ κ: the pairs $`(\omega, \mu)` with
  $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`.
* {forward}`TauCeti.besselEichlerU0` N h: the Eichler matrix of such a pair, as an element of
  $`U^0`.
* {forward}`Matrix.besselDualCols` a c: the $`\varrho`-tuple $`e^* + e a + x c`, as the matrix of
  its columns.
* {forward}`TauCeti.besselU0EquivEichlerParams`: for $`T = \operatorname{diag}(1_{\kappa}, -N)` with
  $`N` not a zero divisor, the bijection $`u \mapsto (\omega(u), \mu(u))` from $`U^0` onto
  {forward}`TauCeti.besselEichlerParams` R ϱ κ.

## Main results

* {forward}`TauCeti.apply_inl_x_of_mem_besselU0`: $`u(e_a, x_i) = \operatorname{star}(\omega_{ia})`.
* {forward}`TauCeti.besselOmega_mul`, {forward}`TauCeti.besselMu_mul`: the composition law.
* {forward}`TauCeti.besselMu_add_conjTranspose`:
  $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`.
* {forward}`TauCeti.besselOmega_inv`, {forward}`TauCeti.besselMu_inv`: the coordinates of $`u^{-1}`.
* {forward}`Matrix.besselEichler_mul`:
  $`E(\omega, \mu) E(\omega', \mu') = E(\omega + \omega', \mu + \mu' + \omega^{\mathsf{H}} \omega')`;
  in particular the Eichler matrices are invertible.
* {forward}`Matrix.besselEichler_mul_besselDualCols`: $`E(\omega, \mu)` sends the tuple
  $`e^* + e a + x c` ({forward}`Matrix.besselDualCols` a c) to
  $`e^* + e(a + \omega^{\mathsf{H}} c - \mu) + x(c - \omega)`.
* {forward}`Matrix.besselEichler_apply_eStar`: the $`e^*`-columns of $`E(\omega, \mu)` are
  {forward}`Matrix.besselDualCols` (-μ) (-ω).
* {forward}`Matrix.conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols`: the split-form
  Gram matrix of {forward}`Matrix.besselDualCols` a c is $`a + a^{\mathsf{H}} + c^{\mathsf{H}} c`.
* {forward}`TauCeti.star_besselEichler_mul_splitGram_mul_besselEichler`: for
  $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega` the Eichler matrix is an isometry of the
  split form of $`\operatorname{diag}(1_{\kappa}, -N)`, for every $`N`; it is block unitriangular
  for the levels and fixes the frame, so it lies in $`U^0`.
* {forward}`TauCeti.besselEichler_besselOmega_besselMu`: for $`N` not a zero divisor every
  $`u \in U^0` is the Eichler matrix of $`(\omega(u), \mu(u))`.

## References

* the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, declarations the source's lemma on the Bessel Haar
  measure of the homogeneous ball, the source's definition of the Eichler matrix, the source's
  composition law of Eichler matrices and the source's characterisation of membership in the Bessel
  subgroup through unipotent elements. There $`U^0` is parametrised by a complex
  $`\varrho \times \kappa` matrix and a real $`\varrho \times \varrho` matrix; here it is identified
  with the pairs $`(\omega, \mu)` with $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`, over
  any commutative ring with involution.
* H. Xue, _Bessel models for real unitary groups: the tempered case_, Duke Math. J. 172 (2023).
-/

public section

open Matrix

namespace Matrix

open TauCeti

variable {R : Type*} {ϱ : ℕ} {κ : Type*}

section Neg

variable [Neg R]

/-- The $`x`-coordinates $`\omega` of a matrix {lean}`u` on the basis of the split form: minus the
entries of its columns at the $`e^*_b` along the vectors $`x_i`, so that
$`\omega(i, b) = -u(x_i, e^*_b)`. -/
def besselOmega (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) : Matrix κ (Fin ϱ) R :=
  of fun i b ↦ -u (.inr (.inl (.inl i))) (.inr (.inr b))

@[simp] lemma besselOmega_apply (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (i : κ)
    (b : Fin ϱ) : besselOmega u i b = -u (.inr (.inl (.inl i))) (.inr (.inr b)) := (rfl)

/-- The $`e`-coordinates $`\mu` of a matrix {lean}`u` on the basis of the split form: minus the
entries of its columns at the $`e^*_b` along the vectors $`e_a`, so that
$`\mu(a, b) = -u(e_a, e^*_b)`. -/
def besselMu (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) : Matrix (Fin ϱ) (Fin ϱ) R :=
  of fun a b ↦ -u (.inl a) (.inr (.inr b))

@[simp] lemma besselMu_apply (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (a b : Fin ϱ) :
    besselMu u a b = -u (.inl a) (.inr (.inr b)) := (rfl)

end Neg

section One

variable [NegZeroClass R] [One R] [DecidableEq κ]

/-- The identity matrix has $`x`-coordinates $`\omega = 0`. -/
@[simp] lemma besselOmega_one :
    besselOmega (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = 0 := by
  ext i b
  simp

/-- The identity matrix has $`e`-coordinates $`\mu = 0`. -/
@[simp] lemma besselMu_one : besselMu (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = 0 := by
  ext a b
  simp

end One

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section FrameFixing

variable {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {u v : unitaryGroupOf (splitGram ϱ T)}

/-- *The composition law of $`\omega`.* For $`u \in U` and {lean}`v` an isometry fixing the frame,
$`\omega(uv) = \omega(u) + \omega(v)`. -/
theorem besselOmega_mul (hu : u ∈ besselU ϱ T) (hv : v ∈ frameFixingSubgroup ϱ T) :
    besselOmega (((u * v : unitaryGroupOf _) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      besselOmega ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) +
        besselOmega ((v : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  -- the entries of `u` at `(x_i, e_a)` vanish: `x_i` has a higher level than `e_a`
  have hxe (i : κ) (a : Fin ϱ) :
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inl (.inl i))) (.inl a) = 0 :=
    ((mem_besselU ϱ _).mp hu).blockTriangular (by simp)
  ext i b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, hxe, apply_middle_middle_of_mem_besselU hu,
    apply_eStar_of_mem_frameFixingSubgroup hv, Matrix.one_apply]

/-- The $`x`-coordinates of $`u^{-1}` for $`u \in U^0`: $`\omega(u^{-1}) = -\omega(u)`. The inverse
is written as the matrix inverse of {lean}`u`, the simp normal form of the coercion of $`u^{-1}`. -/
@[simp] theorem besselOmega_inv (hu : u ∈ besselU0 ϱ T) :
    besselOmega ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)⁻¹ =
      -besselOmega ((u : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  have h := besselOmega_mul (besselU0_le_besselU ϱ _ hu) ((mem_besselU0 ϱ _).mp (inv_mem hu)).2
  simp only [mul_inv_cancel, OneMemClass.coe_one, Units.val_one, besselOmega_one,
    InvMemClass.coe_inv, Matrix.coe_units_inv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- *The $`e`-coordinates of $`u^{-1}`.* For every isometry {lean}`u` of the split form,
$`\mu(u^{-1}) = \mu(u)^{\mathsf{H}}`. The inverse is written as the matrix inverse of {lean}`u`, the
simp normal form of the coercion of $`u^{-1}`. -/
@[simp] theorem besselMu_inv (u : unitaryGroupOf (splitGram ϱ T)) :
    besselMu ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)⁻¹ =
      (besselMu ((u : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ := by
  rw [← Matrix.coe_units_inv, ← InvMemClass.coe_inv]
  -- the entry `(e*_a, e*_b)` of `uᴴ G = G u⁻¹`
  have h := unitaryGroupOf.conjTranspose_mul_mul_mul_cancel u
    (((u⁻¹ : unitaryGroupOf _) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  rw [InvMemClass.coe_inv, Units.mul_inv, Matrix.mul_one] at h
  ext a b
  have hab := congrFun (congrFun h (.inr (.inr a))) (.inr (.inr b))
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Matrix.one_apply,
    hyperbolicGram_inl_eStar, hyperbolicGram_middle_eStar, hyperbolicGram_eStar_eStar,
    hyperbolicGram_eStar_inl, hyperbolicGram_eStar_middle, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero] at hab
  simpa [InvMemClass.coe_inv] using hab.symm

end FrameFixing

variable {N : R} {u v : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

/-- *The column of $`u \in U^0` at $`x_i`.* Its entry at $`e_a` is
$`\operatorname{star}(\omega_{ia})`. -/
theorem apply_inl_x_of_mem_besselU0 (hu : u ∈ besselU0 ϱ (middleGram N)) (a : Fin ϱ) (i : κ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inl a) (.inr (.inl (.inl i))) =
      star (besselOmega ((u : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i a) := by
  have hU := (mem_besselU0 ϱ _).mp hu
  -- the entry `(x_i, e*_a)` of `uᴴ G u = G`: `star (u (e_a, x_i)) + u (x_i, e*_a) = 0`
  have h := congrFun (congrFun (unitaryGroupOf.conjTranspose_mul_mul_cancel u)
    (.inr (.inl (.inl i)))) (.inr (.inr a))
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, apply_eStar_of_mem_frameFixingSubgroup hU.2,
    Matrix.one_apply, Sum.inr.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hyperbolicGram_inl_inl, zero_mul, Finset.sum_const_zero,
    hyperbolicGram_inl_middle, add_zero, hyperbolicGram_inl_eStar, zero_add,
    apply_middle_middle_of_mem_besselU hU.1, Sum.inl.injEq, apply_ite (star : R → R), star_one,
    star_zero, hyperbolicGram_middle_inl, hyperbolicGram_middle_middle, hyperbolicGram_middle_eStar,
    ite_mul, one_mul, middleGram_inl_inl, Finset.sum_ite_eq, middleGram_inl_inr, reduceCtorEq,
    hyperbolicGram_eStar_inl, hyperbolicGram_eStar_middle, hyperbolicGram_eStar_eStar] at h
  rw [besselOmega_apply, ← neg_eq_of_add_eq_zero_right h]
  simp

/-- *The composition law of $`\mu`.* For $`u \in U^0` and {lean}`v` an isometry fixing the frame,
$`\mu(uv) = \mu(u) + \mu(v) + \omega(u)^{\mathsf{H}} \omega(v)`. -/
theorem besselMu_mul (hu : u ∈ besselU0 ϱ (middleGram N))
    (hv : v ∈ frameFixingSubgroup ϱ (middleGram N)) :
    besselMu (((u * v : unitaryGroupOf _) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      besselMu ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) +
        besselMu ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) +
        (besselOmega ((u : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ *
          besselOmega ((v : GL (BesselIndex ϱ κ) R) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  have hU := (mem_besselU0 ϱ _).mp hu
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, apply_inl_of_mem_frameFixingSubgroup hU.2,
    apply_z_of_mem_frameFixingSubgroup hU.2, apply_inl_x_of_mem_besselU0 hu,
    apply_eStar_of_mem_frameFixingSubgroup hv, Matrix.one_apply, add_right_comm]

/-- *The hermitian part of $`\mu`.* For an isometry {lean}`u` of the split form of
$`\operatorname{diag}(1_{\kappa}, -N)` fixing the frame,
$`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`. -/
theorem besselMu_add_conjTranspose (hu : u ∈ frameFixingSubgroup ϱ (middleGram N)) :
    besselMu ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) +
        (besselMu ((u : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ =
      (besselOmega ((u : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ *
        besselOmega ((u : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  ext a b
  -- the entry `(e*_a, e*_b)` of `uᴴ G u = G`; the `z`-term vanishes since `N u (z, e*_b) = 0`
  have h := congrFun (congrFun (unitaryGroupOf.conjTranspose_mul_mul_cancel u)
    (.inr (.inr a))) (.inr (.inr b))
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, apply_eStar_of_mem_frameFixingSubgroup hu,
    Matrix.one_apply, Sum.inr.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hyperbolicGram_inl_inl, zero_mul, Finset.sum_const_zero,
    hyperbolicGram_inl_middle, add_zero, hyperbolicGram_inl_eStar, zero_add,
    hyperbolicGram_middle_inl, hyperbolicGram_middle_middle, hyperbolicGram_middle_eStar,
    middleGram_inl_inl, ite_mul, one_mul, Finset.sum_ite_eq, middleGram_inl_inr, middleGram_inr_inl,
    middleGram_inr_inr, neg_mul, mul_apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup hu, neg_zero,
    apply_ite (star : R → R), star_one, star_zero, hyperbolicGram_eStar_inl,
    hyperbolicGram_eStar_middle, hyperbolicGram_eStar_eStar] at h
  simp only [Matrix.add_apply, besselMu_apply, conjTranspose_apply, star_neg, Matrix.mul_apply,
    besselOmega_apply, mul_neg, neg_mul, neg_neg]
  linear_combination -h

end TauCeti

/-! ### The Eichler matrix of a pair $`(\omega, \mu)` -/

namespace Matrix

open TauCeti

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

section DualCols

omit [DecidableEq κ]

variable [Zero R] [One R]

/-- The {lean}`ϱ`-tuple $`e^* + e a + x c` on the basis of the split form, as the matrix of its
columns: its column $`b` is $`e^*_b + \sum_a a_{ab} e_a + \sum_i c_{ib} x_i`. -/
def besselDualCols (a : Matrix (Fin ϱ) (Fin ϱ) R) (c : Matrix κ (Fin ϱ) R) :
    Matrix (BesselIndex ϱ κ) (Fin ϱ) R :=
  fromRows a (fromRows (fromRows c 0) 1)

theorem besselDualCols_def (a : Matrix (Fin ϱ) (Fin ϱ) R) (c : Matrix κ (Fin ϱ) R) :
    besselDualCols a c = fromRows a (fromRows (fromRows c 0) 1) :=
  (rfl)

end DualCols

section Ring

variable [Ring R] [StarAddMonoid R]

/-- *The Eichler matrix* of $`\omega \in M_{\kappa\times\varrho}(R)` and $`\mu \in M_{\varrho}(R)`
on the basis of the split form: it fixes the frame $`(e_0, \ldots, e_{\varrho-1}, z)` and sends
$`x_i \mapsto x_i + \sum_a \operatorname{star}(\omega_{ia}) e_a` and
$`e^*_b \mapsto e^*_b - \sum_i \omega_{ib} x_i - \sum_a \mu_{ab} e_a`. -/
def besselEichler (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
  fromBlocks 1 (fromCols (fromCols ωᴴ 0) (-μ)) 0 (fromBlocks 1 (fromRows (-ω) 0) 0 1)

theorem besselEichler_def (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    besselEichler ω μ =
      fromBlocks 1 (fromCols (fromCols ωᴴ 0) (-μ)) 0 (fromBlocks 1 (fromRows (-ω) 0) 0 1) :=
  (rfl)

/-- The Eichler matrix of $`(\omega, \mu)` has $`x`-coordinates {lean}`ω`. -/
@[simp] theorem besselOmega_besselEichler (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) : besselOmega (besselEichler ω μ) = ω := by
  ext i b
  simp [besselEichler_def]

/-- The Eichler matrix of $`(\omega, \mu)` has $`e`-coordinates {lean}`μ`. -/
@[simp] theorem besselMu_besselEichler (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) : besselMu (besselEichler ω μ) = μ := by
  ext a b
  simp [besselEichler_def]

/-- The Eichler matrix of $`(0, 0)` is the identity matrix. -/
@[simp] theorem besselEichler_zero_zero :
    besselEichler (0 : Matrix κ (Fin ϱ) R) (0 : Matrix (Fin ϱ) (Fin ϱ) R) = 1 := by
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;> simp [besselEichler_def, Matrix.one_apply]

/-- The Eichler matrix is block unitriangular for the levels. -/
theorem blockUnitriangular_besselEichler (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) : (besselEichler ω μ).BlockUnitriangular splitLevel := by
  rw [blockUnitriangular_iff_forall_le]
  rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) hab <;>
    simp only [splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hab <;>
    first | omega | simp [besselEichler_def, Matrix.one_apply]

/-- The Eichler matrix fixes the frame: its columns at the frame vectors are those of $`1`. -/
theorem besselEichler_apply_besselFrame (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R)
    (i : BesselIndex ϱ κ) (b : Fin (ϱ + 1)) :
    besselEichler ω μ i (besselFrame b) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame b) := by
  induction b using Fin.lastCases <;> rcases i with a | (i | ⟨⟩) | a <;>
    simp [besselEichler_def, Matrix.one_apply]

/-- The $`e^*`-columns of the Eichler matrix {lean}`besselEichler ω μ` are
{lean}`besselDualCols (-μ) (-ω)`. -/
theorem besselEichler_apply_eStar (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R)
    (i : BesselIndex ϱ κ) (b : Fin ϱ) :
    besselEichler ω μ i (.inr (.inr b)) = besselDualCols (-μ) (-ω) i b := by
  rcases i with a | (x | ⟨⟩) | a <;> simp [besselEichler_def, besselDualCols_def]

variable [Fintype κ]

/-- *The composition law of Eichler matrices*:
$`E(\omega, \mu) E(\omega', \mu') = E(\omega + \omega', \mu + \mu' + \omega^{\mathsf{H}} \omega')`.
-/
theorem besselEichler_mul (ω ω' : Matrix κ (Fin ϱ) R) (μ μ' : Matrix (Fin ϱ) (Fin ϱ) R) :
    besselEichler ω μ * besselEichler ω' μ' = besselEichler (ω + ω') (μ + μ' + ωᴴ * ω') := by
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [besselEichler_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> abel

/-- The Eichler matrix of $`(\omega, \mu)` is invertible, with inverse the Eichler matrix of
$`(-\omega, \omega^{\mathsf{H}} \omega - \mu)`. -/
theorem besselEichler_mul_besselEichler_neg (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) : besselEichler ω μ * besselEichler (-ω) (ωᴴ * ω - μ) = 1 := by
  rw [besselEichler_mul, add_neg_cancel, Matrix.mul_neg, add_sub_cancel, add_neg_cancel,
    besselEichler_zero_zero]

/-- The Eichler matrix of $`(-\omega, \omega^{\mathsf{H}} \omega - \mu)` is a left inverse of that
of $`(\omega, \mu)`. -/
theorem besselEichler_neg_mul_besselEichler (ω : Matrix κ (Fin ϱ) R)
    (μ : Matrix (Fin ϱ) (Fin ϱ) R) : besselEichler (-ω) (ωᴴ * ω - μ) * besselEichler ω μ = 1 := by
  rw [besselEichler_mul, neg_add_cancel, conjTranspose_neg, Matrix.neg_mul, sub_add_cancel,
    add_neg_cancel, besselEichler_zero_zero]

/-- *The Eichler matrix of $`(\omega, \mu)` acts on the tuples $`e^* + e a + x c`* by
$`(a, c) \mapsto (a + \omega^{\mathsf{H}} c - \mu, c - \omega)`. -/
theorem besselEichler_mul_besselDualCols (ω c : Matrix κ (Fin ϱ) R)
    (μ a : Matrix (Fin ϱ) (Fin ϱ) R) :
    besselEichler ω μ * besselDualCols a c = besselDualCols (a + ωᴴ * c - μ) (c - ω) := by
  ext (i | (i | ⟨⟩) | i) b <;>
    simp [besselEichler_def, besselDualCols_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply] <;> abel

end Ring

/-- The split-form Gram matrix of {lean}`besselDualCols a c` is {lean}`a + aᴴ + cᴴ * c`. -/
theorem conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols [Ring R] [StarRing R]
    [Fintype κ] (N : R) (a : Matrix (Fin ϱ) (Fin ϱ) R) (c : Matrix κ (Fin ϱ) R) :
    (besselDualCols a c)ᴴ * splitGram ϱ (middleGram (κ := κ) N) * besselDualCols a c =
      a + aᴴ + cᴴ * c := by
  have hm : middleGram (κ := κ) N * fromRows c (0 : Matrix Unit (Fin ϱ) R) = fromRows c 0 := by
    ext (i | ⟨⟩) b <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hJD : splitGram ϱ (middleGram (κ := κ) N) * besselDualCols a c =
      fromRows 1 (fromRows (fromRows c 0) a) := by
    rw [besselDualCols_def, splitGram, hyperbolicGram_eq_fromBlocks]
    simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows, hm]
  rw [Matrix.mul_assoc, hJD, besselDualCols_def]
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, conjTranspose_zero, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
    add_zero]
  abel

/-- The inverse of the Eichler matrix of $`(\omega, \mu)` is the Eichler matrix of
$`(-\omega, \omega^{\mathsf{H}} \omega - \mu)`.
-/
@[simp] theorem inv_besselEichler [CommRing R] [StarAddMonoid R] [Fintype κ]
    (ω : Matrix κ (Fin ϱ) R) (μ : Matrix (Fin ϱ) (Fin ϱ) R) :
    (besselEichler ω μ)⁻¹ = besselEichler (-ω) (ωᴴ * ω - μ) :=
  inv_eq_right_inv (besselEichler_mul_besselEichler_neg ω μ)

end Matrix

namespace TauCeti

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ]

section Ring

variable [Ring R] [StarAddMonoid R]

variable (R ϱ κ) in
/-- The pairs $`(\omega, \mu)` with $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`: the
coordinates of the elements of $`U^0`. -/
def besselEichlerParams : Set (Matrix κ (Fin ϱ) R × Matrix (Fin ϱ) (Fin ϱ) R) :=
  {p | p.2 + p.2ᴴ = p.1ᴴ * p.1}

@[simp] theorem mem_besselEichlerParams {p : Matrix κ (Fin ϱ) R × Matrix (Fin ϱ) (Fin ϱ) R} :
    p ∈ besselEichlerParams R ϱ κ ↔ p.2 + p.2ᴴ = p.1ᴴ * p.1 :=
  (Iff.rfl)

end Ring

variable [CommRing R] [StarRing R] [DecidableEq κ] {ω : Matrix κ (Fin ϱ) R}
  {μ : Matrix (Fin ϱ) (Fin ϱ) R}

/-- *The Eichler matrix of $`(\omega, \mu)` is an isometry of the split form* of
$`\operatorname{diag}(1_{\kappa}, -N)` when $`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`,
whatever {lean}`N`. -/
theorem star_besselEichler_mul_splitGram_mul_besselEichler (N : R) (h : μ + μᴴ = ωᴴ * ω) :
    star (besselEichler ω μ) * splitGram ϱ (middleGram (κ := κ) N) * besselEichler ω μ =
      splitGram ϱ (middleGram N) := by
  have h' (a b : Fin ϱ) := congrFun₂ h a b
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.mul_apply] at h'
  -- the rows of `J E` are those of `E`, with `e_a` and `e*_a` exchanged
  rw [Matrix.mul_assoc]
  ext c d
  simp only [Matrix.mul_apply (M := star _), Fintype.sum_sum_type, splitGram_mul_apply_inl,
    splitGram_mul_apply_eStar, splitGram_mul_apply_middle]
  -- the entry `(e*_a, e*_b)` is the relation `μ + μᴴ = ωᴴ ω`
  rcases c with a | (i | ⟨⟩) | a <;> rcases d with b | (j | ⟨⟩) | b <;>
    simp [besselEichler_def, Matrix.one_apply, apply_ite (star : R → R), eq_comm, ← h']

/-- *The elements of $`U^0` given by their coordinates.* For
$`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`, the Eichler matrix of $`(\omega, \mu)` is an
element of $`U^0`, for the split form of $`\operatorname{diag}(1_{\kappa}, -N)` and any {lean}`N`.
-/
def besselEichlerU0 (N : R) (h : μ + μᴴ = ωᴴ * ω) : besselU0 ϱ (middleGram (κ := κ) N) :=
  ⟨⟨⟨besselEichler ω μ, besselEichler (-ω) (ωᴴ * ω - μ),
      besselEichler_mul_besselEichler_neg ω μ, besselEichler_neg_mul_besselEichler ω μ⟩,
    mem_unitaryGroupOf_iff.2 (star_besselEichler_mul_splitGram_mul_besselEichler N h)⟩,
    (mem_besselU0 ϱ _).2 ⟨(mem_besselU ϱ _).2 (blockUnitriangular_besselEichler ω μ),
      (mem_frameFixingSubgroup ϱ _).2 <| by
        rintro i _ ⟨b, rfl⟩
        exact besselEichler_apply_besselFrame ω μ i b⟩⟩

/-- The matrix of {lean}`besselEichlerU0 N h` is the Eichler matrix of $`(\omega, \mu)`. -/
@[simp] theorem coe_besselEichlerU0 (N : R) (h : μ + μᴴ = ωᴴ * ω) :
    (((besselEichlerU0 N h : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      besselEichler ω μ :=
  (rfl)

/-- The inverse matrix of {lean}`besselEichlerU0 N h` is the Eichler matrix of
$`(-\omega, \omega^{\mathsf{H}} \omega - \mu)`. -/
theorem coe_inv_besselEichlerU0 (N : R) (h : μ + μᴴ = ωᴴ * ω) :
    ((((besselEichlerU0 N h : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
      GL (BesselIndex ϱ κ) R)⁻¹ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      besselEichler (-ω) (ωᴴ * ω - μ) :=
  (rfl)

/-- *An element of $`U^0` is the Eichler matrix of its coordinates $`(\omega, \mu)`*, for the split
form of $`\operatorname{diag}(1_{\kappa}, -N)` with {lean}`N` not a zero divisor. -/
theorem besselEichler_besselOmega_besselMu {N : R} (hN : IsLeftRegular N)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU0 ϱ (middleGram N)) :
    besselEichler (besselOmega ((u : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))
      (besselMu ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) =
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  have hU := (mem_besselU0 ϱ _).mp hu
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [besselEichler_def, Matrix.one_apply, apply_inl_of_mem_frameFixingSubgroup hU.2,
      apply_z_of_mem_frameFixingSubgroup hU.2, apply_inl_x_of_mem_besselU0 hu,
      apply_middle_middle_of_mem_besselU hU.1, apply_eStar_of_mem_frameFixingSubgroup hU.2,
      apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup hN hU.2]

/-- *The coordinates $`(\omega, \mu)` identify $`U^0` with the pairs satisfying
$`\mu + \mu^{\mathsf{H}} = \omega^{\mathsf{H}} \omega`*, for the split form of
$`\operatorname{diag}(1_{\kappa}, -N)` with {lean}`N` not a zero divisor. The inverse sends
$`(\omega, \mu)` to its Eichler matrix ({name}`TauCeti.besselEichlerU0`). -/
def besselU0EquivEichlerParams {N : R} (hN : IsLeftRegular N) :
    besselU0 ϱ (middleGram (κ := κ) N) ≃ besselEichlerParams R ϱ κ where
  toFun u := ⟨(besselOmega ((u : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R), besselMu ((u : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)),
    besselMu_add_conjTranspose ((mem_besselU0 ϱ _).mp u.property).2⟩
  invFun p := besselEichlerU0 N (mem_besselEichlerParams.1 p.property)
  left_inv u := Subtype.ext (unitaryGroupOf.ext (besselEichler_besselOmega_besselMu hN u.property))
  right_inv _ := Subtype.ext (Prod.ext (besselOmega_besselEichler _ _) (besselMu_besselEichler _ _))

/-- The pair attached to $`u \in U^0` by {name}`TauCeti.besselU0EquivEichlerParams` is
$`(\omega(u), \mu(u))`. -/
@[simp] theorem coe_besselU0EquivEichlerParams_apply {N : R} (hN : IsLeftRegular N)
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    (besselU0EquivEichlerParams hN u : Matrix κ (Fin ϱ) R × Matrix (Fin ϱ) (Fin ϱ) R) =
      (besselOmega ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R),
        besselMu ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) :=
  (rfl)

/-- The element of $`U^0` with coordinates {lean}`p` is the Eichler matrix of {lean}`p`. -/
@[simp] theorem besselU0EquivEichlerParams_symm_apply {N : R} (hN : IsLeftRegular N)
    (p : besselEichlerParams R ϱ κ) :
    (besselU0EquivEichlerParams (κ := κ) hN).symm p =
      besselEichlerU0 N (mem_besselEichlerParams.1 p.property) :=
  (rfl)

end TauCeti
