/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Free
public import TauCeti.Algebra.FreeAlgebra.Rescale
public import TauCeti.Algebra.OreExtension.Triangular
public import TauCeti.Algebra.BigOperators.Fin

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew derivatives of the free algebra on the simple generators

Let $`T = R\langle\theta_i : i \in I\rangle` be the free algebra on the simple generators of a
quantum group and let $`\chi : I \to I \to R` record a bicharacter on the simple roots,
$`\chi i j = \chi(\alpha_i, \alpha_j)`. For a word $`x` of multidegree
$`\beta = \alpha_{i1} + \cdots + \alpha_{in}` put
$`\chi(\alpha_i, \beta) = \chi i i_1 \cdots \chi i i_n`. Lusztig's skew derivatives are the linear
maps $`L_i`, $`R_i` of $`T` with $`L_i \theta_j = R_i \theta_j = \delta_{ij}` and, for homogeneous
$`x` and $`y`,

$`L_i (x y) = L_i x \cdot y + \chi(\alpha_i, |x|) x \cdot L_i y`,
$`R_i (x y) = \chi(\alpha_i, |y|) R_i x \cdot y + x \cdot R_i y`.

The factor $`\chi(\alpha_i, |x|)` is the action on $`x` of the diagonal scaling
$`\theta_j \mapsto \chi i j \theta_j` ({name}`FreeAlgebra.diagScale`, from
{module}`TauCeti.Algebra.FreeAlgebra.Rescale`), so $`L_i` is a skew derivation of $`T` twisted by an
algebra endomorphism, and $`R_i` is its mirror image under word reversal. They are the components of
the braided coproduct $`r(x)` along $`\theta_i \otimes T` and $`T \otimes \theta_i`, and they
compute the bilinear form whose radical defines the positive part $`f` of the quantum group.

## Main definitions

* {forward}`TauCeti.freeRemove` $`\chi\ i`: the left skew derivative $`L_i`, a
  {name}`TauCeti.SigmaDerivation` for the scaling $`\operatorname{diagScale}(\chi(i))`.
* {forward}`TauCeti.freeRemoveRight` $`\chi\ i`: the right skew derivative $`R_i`, the conjugate of
  $`L_i` by word reversal.

## Main results

* {forward}`TauCeti.freeRemove_ι_mul`:
  $`L_i(\theta_j x) = \delta_{ij} x + \chi(i, j) \theta_j L_i(x)`, the recursion on words.
* {forward}`TauCeti.freeRemoveRight_mul`: the twisted Leibniz rule of $`R_i`.
* {forward}`TauCeti.lift_mul_sub_mul_lift`: in an algebra where $`e_i`, $`f`, $`\kappa`, $`\kappa'`
  satisfy the torus and mixed relations, $`[x(e), f] = c (R_k(x)(e) \kappa - \kappa' L_k(x)(e))` for
  every $`x` in the free algebra.
* {forward}`TauCeti.freeRemove_diagScale`, {forward}`TauCeti.freeRemoveRight_diagScale`: the skew
  derivatives are homogeneous of degree $`-\alpha_i` for every diagonal scaling.
* {forward}`TauCeti.algebraMapInv_freeRemoveRight`: $`L_i` and $`R_i` have the same constant term.
* {forward}`TauCeti.freeRemove_freeRemoveRight`: $`L_i R_j = R_j L_i` when $`\chi i j = \chi j i`.
* {forward}`TauCeti.freeRemove_ι_pow_succ`: in rank one,
  $`L_i \theta_i^{n+1} = (1 + \chi i i + \cdots + \chi i i^n) \theta_i^n`.
* {forward}`TauCeti.freeRemove_ι_pow_of_ne`: $`L_k \theta_i^n = 0` for $`k \ne i`.
* {forward}`TauCeti.freeRemove_prod_ofFn`: on a word,
  $`L_k \theta_{\mathbf{j}} = \sum_{p, j_p = k} (\prod_{c < p} \chi(k, j_c)) \theta_{\mathbf{j} \setminus p}`.

## Implementation notes

The left skew derivative is the upper-right entry of the algebra map
$`x \mapsto \begin{pmatrix} \operatorname{diagScale}(\chi(i))(x) & L_i(x) \\ 0 & x \end{pmatrix}`
into $`2 \times 2` matrices, produced by the universal property of the free algebra
({name}`TauCeti.SigmaDerivation.ofMatrix`), so its Leibniz rule holds by construction. The right
skew derivative is defined as $`x \mapsto \operatorname{star}(L_i(\operatorname{star}(x)))`, where
{name}`star` is Mathlib's word reversal on the free algebra.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemmas 4.15 and 4.16.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

variable {R I : Type*} [CommSemiring R]

/-! ### The left skew derivative -/

variable [DecidableEq I]

/-- The algebra map
$`x \mapsto \begin{pmatrix} \operatorname{diagScale}(\chi(i))(x) & L_i(x) \\ 0 & x \end{pmatrix}`
whose upper-right entry is the left skew derivative $`L_i`. -/
private def removeMatrix (χ : I → I → R) (i : I) :
    FreeAlgebra R I →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R I) :=
  lift R fun j => !![χ i j • ι R j, if i = j then 1 else 0; 0, ι R j]

private theorem removeMatrix_shape (χ : I → I → R) (i : I) (x : FreeAlgebra R I) :
    removeMatrix χ i x 0 0 = diagScale (χ i) x ∧ removeMatrix χ i x 1 0 = 0 ∧
      removeMatrix χ i x 1 1 = x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 j => simp [removeMatrix]
  | mul x y hx hy =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | add x y hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

/-- The left skew derivative $`L_i` of the free algebra: the skew derivation for the scaling
$`\theta_j \mapsto \chi i j \theta_j` with $`L_i \theta_j = \delta_{ij}`. On homogeneous elements
its Leibniz rule reads $`L_i (x y) = L_i x \cdot y + \chi(\alpha_i, |x|) x \cdot L_i y`. -/
def freeRemove (χ : I → I → R) (i : I) : SigmaDerivation (diagScale (χ i)) :=
  SigmaDerivation.ofMatrix (removeMatrix χ i) (fun x => (removeMatrix_shape χ i x).1)
    (fun x => (removeMatrix_shape χ i x).2.2)

variable (χ : I → I → R)

@[simp]
theorem freeRemove_ι (i j : I) : freeRemove χ i (ι R j) = if i = j then 1 else 0 := by
  simp [freeRemove, removeMatrix]

@[simp]
theorem freeRemove_algebraMap (i : I) (r : R) :
    freeRemove χ i (algebraMap R (FreeAlgebra R I) r) = 0 := by
  simp [freeRemove, Matrix.algebraMap_matrix_apply]

/-- The recursion of the left skew derivative on words:
$`L_i(\theta_j x) = \delta_{ij} x + \chi(i, j) \theta_j L_i(x)`. -/
theorem freeRemove_ι_mul (i j : I) (x : FreeAlgebra R I) :
    freeRemove χ i (ι R j * x) =
      (if i = j then x else 0) + χ i j • (ι R j * freeRemove χ i x) := by
  rw [SigmaDerivation.leibniz, diagScale_ι, freeRemove_ι, smul_mul_assoc, add_comm]
  split_ifs <;> simp

/-- The left skew derivatives are homogeneous of degree $`-\alpha_i`: for every diagonal scaling,
$`L_i(c \cdot x) = c_i (c \cdot L_i(x))`. -/
theorem freeRemove_diagScale (i : I) (c : I → R) (x : FreeAlgebra R I) :
    freeRemove χ i (diagScale c x) = c i • diagScale c (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    simp only [diagScale_ι, map_smul, freeRemove_ι]
    split_ifs with h
    · simp [h]
    · simp
  | mul x y hx hy =>
    simp only [map_mul, SigmaDerivation.leibniz, hx, hy, map_add, smul_add, mul_smul_comm,
      smul_mul_assoc, diagScale_comm c (χ i)]
  | add x y hx hy => simp [hx, hy]

/-- The left skew derivatives commute with relabelling the generators along an injective map
$`f : J \to I`, for the bicharacter pulled back along {lean}`f`: $`L_{f(j)}(f(x)) = f(L_j(x))`. -/
theorem freeRemove_lift_ι_comp {J : Type*} [DecidableEq J] {f : J → I}
    (hf : Function.Injective f) (j : J) (x : FreeAlgebra R J) :
    freeRemove χ (f j) (lift R (ι R ∘ f) x) =
      lift R (ι R ∘ f) (freeRemove (fun a b ↦ χ (f a) (f b)) j x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul k x hx => simp [freeRemove_ι_mul, hx, hf.eq_iff, apply_ite]

/-- In rank one, $`L_i \theta_i^{n+1} = (1 + \chi i i + \cdots + \chi i i^n) \theta_i^n`. -/
theorem freeRemove_ι_pow_succ (i : I) (n : ℕ) :
    freeRemove χ i (ι R i ^ (n + 1)) = (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • ι R i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', freeRemove_ι_mul, ih, Finset.sum_range_succ' _ (n + 1)]
    simp [smul_smul, Finset.mul_sum, add_smul, ← pow_succ', add_comm]

/-- A left skew derivative kills every power of a different generator: $`L_k \theta_i^n = 0` for
$`k \ne i`. -/
theorem freeRemove_ι_pow_of_ne {k i : I} (hki : k ≠ i) (n : ℕ) :
    freeRemove χ k (ι R i ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', freeRemove_ι_mul, ih]; simp [hki]

/-- The left skew derivative of a word removes one occurrence of its letter, weighted by {lean}`χ`
against the letters before it:
$`L_k \theta_{\mathbf{j}} = \sum_{p, j_p = k} (\prod_{c < p} \chi(k, j_c)) \theta_{\mathbf{j} \setminus p}`.
-/
theorem freeRemove_prod_ofFn (k : I) {n : ℕ} (j : Fin (n + 1) → I) :
    freeRemove χ k (List.ofFn fun a ↦ ι R (j a)).prod =
      ∑ p, (if k = j p then ∏ c ∈ Finset.Iio p, χ k (j c) else 0) •
        (List.ofFn fun a ↦ ι R (p.removeNth j a)).prod := by
  induction n with
  | zero =>
    have h0 : Finset.Iio (0 : Fin 1) = ∅ := by ext c; simp
    simp [h0]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, freeRemove_ι_mul, ih, Finset.mul_sum, Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have h0 : Finset.Iio (0 : Fin (n + 2)) = ∅ := by ext c; simp
      simp only [h0, Finset.prod_empty, Fin.removeNth_zero]
      split_ifs <;> simp [Fin.tail]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_Iio_succ, List.ofFn_succ, List.prod_cons, mul_smul_comm, smul_smul]
      simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      split_ifs <;> simp [mul_comm]

/-! ### The right skew derivative -/

/-- The right skew derivative $`R_i` of the free algebra, the conjugate of the left skew derivative
by word reversal: $`R_i \theta_j = \delta_{ij}` and, on homogeneous elements,
$`R_i (x y) = \chi(\alpha_i, |y|) R_i x \cdot y + x \cdot R_i y`. -/
def freeRemoveRight (i : I) : FreeAlgebra R I →ₗ[R] FreeAlgebra R I where
  toFun x := star (freeRemove χ i (star x))
  map_add' x y := by simp
  map_smul' r x := by simp

theorem freeRemoveRight_eq_star (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i x = star (freeRemove χ i (star x)) :=
  (rfl)

/-- Word reversal exchanges the two skew derivatives. -/
theorem freeRemove_star (i : I) (x : FreeAlgebra R I) :
    freeRemove χ i (star x) = star (freeRemoveRight χ i x) := by
  rw [freeRemoveRight_eq_star, star_star]

/-- The mirror of {name}`freeRemove_star`:
$`R_i(\operatorname{star}(x)) = \operatorname{star}(L_i(x))`. -/
theorem freeRemoveRight_star (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (star x) = star (freeRemove χ i x) := by
  rw [freeRemoveRight_eq_star, star_star]

@[simp]
theorem freeRemoveRight_ι (i j : I) : freeRemoveRight χ i (ι R j) = if i = j then 1 else 0 := by
  rw [freeRemoveRight_eq_star, star_ι, freeRemove_ι]
  split_ifs <;> simp

@[simp]
theorem freeRemoveRight_algebraMap (i : I) (r : R) :
    freeRemoveRight χ i (algebraMap R (FreeAlgebra R I) r) = 0 := by
  simp [freeRemoveRight_eq_star]

@[simp]
theorem freeRemoveRight_one (i : I) : freeRemoveRight χ i 1 = 0 := by
  simp [freeRemoveRight_eq_star]

/-- The twisted Leibniz rule of the right skew derivative:
$`R_i(x y) = x R_i(y) + R_i(x) \cdot (\chi(i)) \cdot y`, where $`(\chi i) \cdot y` is the scaling
$`\theta_j \mapsto \chi i j \theta_j`. -/
theorem freeRemoveRight_mul (i : I) (x y : FreeAlgebra R I) :
    freeRemoveRight χ i (x * y) =
      x * freeRemoveRight χ i y + freeRemoveRight χ i x * diagScale (χ i) y := by
  simp [freeRemoveRight_eq_star, SigmaDerivation.leibniz, star_diagScale, add_comm]

/-! ### Commutators of words with skew-derivation targets -/

/-- *The commutator of a word in the $`e_i` with a lowering generator.* Let {lean}`κ`, {lean}`κ'` be
elements of an algebra {lean}`A` with $`\kappa e_i = \chi k i e_i \kappa` and
$`e_i \kappa' = \chi k i \kappa' e_i`, and let $`e_i f - f e_i = \delta_{ki} c (\kappa - \kappa')`.
Then for every {lean}`x` in the free algebra,
$`x(e) f - f x(e) = c (R_k(x)(e) \kappa - \kappa' L_k(x)(e))`, with $`L_k`, $`R_k` the left and
right skew derivatives for {lean}`χ`. -/
theorem lift_mul_sub_mul_lift {A : Type*} [Ring A] [Algebra R A] {e : I → A} {k : I} {κ κ' f : A}
    {c : R} (hκ : ∀ i, κ * e i = χ k i • (e i * κ)) (hκ' : ∀ i, e i * κ' = χ k i • (κ' * e i))
    (hcomm : ∀ i, e i * f - f * e i = if k = i then c • (κ - κ') else 0) (x : FreeAlgebra R I) :
    lift R e x * f - f * lift R e x =
      c • (lift R e (freeRemoveRight χ k x) * κ - κ' * lift R e (freeRemove χ k x)) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i =>
    rw [lift_ι_apply, hcomm i, freeRemoveRight_ι, freeRemove_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    have hxy : lift R e (x * y) * f - f * lift R e (x * y) =
        lift R e x * (lift R e y * f - f * lift R e y) +
          (lift R e x * f - f * lift R e x) * lift R e y := by
      simp only [map_mul, mul_sub, sub_mul, mul_assoc]; abel
    rw [hxy, hx, hy, freeRemoveRight_mul, SigmaDerivation.leibniz]
    simp only [map_add, map_mul, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
      mul_assoc, mul_lift_eq_lift_diagScale_mul (χ k) hκ y, ← mul_assoc (lift R e x) κ',
      lift_mul_eq_mul_lift_diagScale (χ k) hκ', add_mul, mul_add]
    congr 1
    abel
  | add x y hx hy =>
    have hxy : lift R e (x + y) * f - f * lift R e (x + y) =
        (lift R e x * f - f * lift R e x) + (lift R e y * f - f * lift R e y) := by
      simp only [map_add, add_mul, mul_add]; abel
    rw [hxy, hx, hy, ← smul_add, map_add, map_add, map_add, map_add, add_mul, mul_add]
    congr 1
    abel

/-- The recursion of the right skew derivative on words:
$`R_i(x \theta_j) = \delta_{ij} x + \chi(i, j) R_i(x) \theta_j`. -/
theorem freeRemoveRight_mul_ι (i j : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (x * ι R j) =
      (if i = j then x else 0) + χ i j • (freeRemoveRight χ i x * ι R j) := by
  rw [freeRemoveRight_mul, freeRemoveRight_ι, diagScale_ι, mul_smul_comm]
  split_ifs <;> simp

/-- The right skew derivatives are homogeneous of degree $`-\alpha_i`: for every diagonal scaling,
$`R_i(c \cdot x) = c_i (c \cdot R_i(x))`. -/
theorem freeRemoveRight_diagScale (i : I) (c : I → R) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (diagScale c x) = c i • diagScale c (freeRemoveRight χ i x) := by
  rw [freeRemoveRight_eq_star, freeRemoveRight_eq_star, star_diagScale,
    freeRemove_diagScale, FreeAlgebra.star_smul, star_diagScale]

/-- The two skew derivatives have the same constant term: both read off the coefficient of
$`\theta_i`. -/
theorem algebraMapInv_freeRemoveRight (i : I) (x : FreeAlgebra R I) :
    algebraMapInv (freeRemoveRight χ i x) = algebraMapInv (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    simp only [freeRemoveRight_ι, freeRemove_ι]
  | mul x y hx hy =>
    simp [freeRemoveRight_mul, SigmaDerivation.leibniz, hx, hy, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-! ### Commutation of the two skew derivatives -/

/-- *The left and right skew derivatives commute*: $`L_i R_j = R_j L_i` whenever
{lean}`χ i j = χ j i`. -/
theorem freeRemove_freeRemoveRight {i j : I} (h : χ i j = χ j i) (x : FreeAlgebra R I) :
    freeRemove χ i (freeRemoveRight χ j x) = freeRemoveRight χ j (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 k =>
    simp only [freeRemoveRight_ι, freeRemove_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    simp only [freeRemoveRight_mul, SigmaDerivation.leibniz, map_add, freeRemove_diagScale,
      freeRemoveRight_diagScale, hx, hy, h, mul_smul_comm, smul_mul_assoc]
    abel
  | add x y hx hy => simp [hx, hy]

end TauCeti
