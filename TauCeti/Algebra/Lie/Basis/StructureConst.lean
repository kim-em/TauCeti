/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Subalgebra.LieSpan
import scripts.DocRoles

set_option doc.verso true

/-!
# Structure constants of a Lie algebra in a basis

For a basis $`e` of a Lie algebra $`L` over a commutative ring $`R`, the structure constants
{forward_lean (ns := Module.Basis)}`∀ {ι R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (e : Module.Basis ι R L) (i j l : ι), Module.Basis.lieStructureConst e i j l = e.repr ⁅e i, e j⁆ l`
are the coordinates of the brackets of basis vectors, so that
$`[e(i), e(j)] = \sum_l c(i, j, l) \cdot e(l)`. They determine the bracket of arbitrary elements
({forward}`Module.Basis.repr_lie`), and they satisfy the two identities that encode the axioms of a
Lie algebra: antisymmetry ({forward}`Module.Basis.lieStructureConst_skew`, together with
{forward}`Module.Basis.lieStructureConst_self`) and the Jacobi identity in coordinates
({forward}`Module.Basis.lieStructureConst_jacobi`).

## Arithmetic of brackets in coordinates

Quantitative theories of nilpotent Lie algebras, such as Green and Tao's theory of rational Mal'cev
bases, measure elements by the denominators and sizes of their coordinates. A family of coordinates
_lies in $`D^{-1}\mathbb{Z}` with numerators at most $`N`_ when each coordinate multiplied by $`D`
is an integer of absolute value at most $`N`; this is spelled out as
{lean}`fun {R : Type} [CommRing R] (D N : ℕ) (a : R) => ∃ z : ℤ, (D : R) * a = z ∧ |z| ≤ N`, which
makes sense over every commutative ring. If the structure constants lie in $`D^{-1}\mathbb{Z}` with
numerators at most $`N`, then:

* {forward}`Module.Basis.exists_mul_repr_lie_eq_intCast`: when the coordinates of $`x` lie in
  $`D_x^{-1}\mathbb{Z}` and those of $`y` in $`D_y^{-1}\mathbb{Z}`, with numerators at most $`N_x`
  and $`N_y`, the coordinates of $`[x, y]` lie in $`(D D_x D_y)^{-1}\mathbb{Z}` with numerators at
  most $`d^2 N_x N_y N`, where $`d` is the dimension;
* {forward}`Module.Basis.exists_mul_repr_rightNormedBracket_eq_intCast`: a right-normed bracket of
  $`n` vectors, each with coordinates in $`D_x^{-1}\mathbb{Z}` with numerators at most $`N_x`, has
  coordinates in $`(D^{n-1} D_x^n)^{-1}\mathbb{Z}` with numerators at most $`(d^2 N)^{n-1} N_x^n`;
* {forward}`Module.Basis.exists_mul_repr_rightNormedBracket_self_eq_intCast`: a right-normed bracket
  of $`n \ge 2` basis vectors has coordinates in $`(D^{n-1})^{-1}\mathbb{Z}` with numerators at most
  $`d^{n-2} N^{n-1}`.

Over $`\mathbb{Q}`, dividing by the denominators turns these into the bounds $`d^2 A B M`,
$`(d^2 M)^{n-1} A^n` and $`d^{n-2} M^{n-1}` on the absolute values of the coordinates, where
$`M = N / D` bounds the structure constants and $`A = N_x / D_x` and $`B = N_y / D_y` bound the
coordinates of the factors.

## References

* B. Green and T. Tao, _The quantitative behaviour of polynomial orbits on nilmanifolds_,
  Ann. of Math. *175* (2012), §2 and Appendix A.
-/

public section

open Finset

namespace Module.Basis

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The *structure constants* of a basis {lean}`e` of a Lie algebra:
{lean}`e.lieStructureConst i j l` is the {lean}`l`-th coordinate of {lean}`⁅e i, e j⁆`, so that
$`[e(i), e(j)] = \sum_l c(i, j, l) \cdot e(l)`. -/
noncomputable def lieStructureConst (e : Basis ι R L) (i j l : ι) : R :=
  e.repr ⁅e i, e j⁆ l

variable (e : Basis ι R L)

/-- The structure constant $`c(i, j, l)` is the {lean}`l`-th coordinate of {lean}`⁅e i, e j⁆`. -/
theorem lieStructureConst_def (i j l : ι) : e.lieStructureConst i j l = e.repr ⁅e i, e j⁆ l :=
  (rfl)

/-- The bracket of two basis vectors expands in the basis with the structure constants as
coefficients. -/
@[simp]
theorem sum_lieStructureConst_smul [Fintype ι] (i j : ι) :
    ∑ l, e.lieStructureConst i j l • e l = ⁅e i, e j⁆ :=
  e.sum_repr _

/-- The structure constants vanish on the diagonal: {lean}`⁅e i, e i⁆ = 0`. -/
@[simp]
theorem lieStructureConst_self (i l : ι) : e.lieStructureConst i i l = 0 := by
  simp [lieStructureConst_def]

/-- *Antisymmetry* of the structure constants, the coordinate form of {name}`lie_skew`. -/
theorem lieStructureConst_skew (i j l : ι) :
    -e.lieStructureConst j i l = e.lieStructureConst i j l := by
  simp only [lieStructureConst_def, ← neg_apply, ← map_neg, lie_skew]

/-- The coordinates of the bracket of a basis vector with an arbitrary element. -/
theorem repr_self_lie [Fintype ι] (i : ι) (y : L) (l : ι) :
    e.repr ⁅e i, y⁆ l = ∑ m, e.repr y m * e.lieStructureConst i m l := by
  conv_lhs => rw [← e.sum_repr y, lie_sum]
  simp only [lie_smul, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, lieStructureConst_def]

/-- *The bracket in coordinates*: the coordinates of {lean}`⁅x, y⁆` are the bilinear expressions
$`\sum_i \sum_j x_i y_j c(i, j, l)` in the coordinates of {lean}`x` and {lean}`y`. -/
theorem repr_lie [Fintype ι] (x y : L) (l : ι) :
    e.repr ⁅x, y⁆ l = ∑ i, ∑ j, e.repr x i * e.repr y j * e.lieStructureConst i j l := by
  rw [e.repr_lie_eq_sum]
  simp only [repr_self_lie, mul_sum, mul_assoc]

/-- *The Jacobi identity in coordinates*: the coordinate form of {name}`lie_jacobi` for the basis
vectors {lean}`e i`, {lean}`e j`, {lean}`e k`. -/
theorem lieStructureConst_jacobi [Fintype ι] (i j k l : ι) :
    ∑ m, (e.lieStructureConst j k m * e.lieStructureConst i m l +
      e.lieStructureConst k i m * e.lieStructureConst j m l +
      e.lieStructureConst i j m * e.lieStructureConst k m l) = 0 := by
  have h := congr($(e.repr.congr_arg (lie_jacobi (e i) (e j) (e k))) l)
  rw [map_add, map_add, add_apply, add_apply, repr_self_lie e i ⁅e j, e k⁆,
    repr_self_lie e j ⁅e k, e i⁆, repr_self_lie e k ⁅e i, e j⁆] at h
  simpa only [← lieStructureConst_def, map_zero, zero_apply, sum_add_distrib] using h

/-! ### Denominators and sizes of brackets in coordinates -/

variable [Fintype ι] {D N : ℕ}

/-- If the structure constants of {lean}`e` lie in $`D^{-1}\mathbb{Z}` with numerators at most
{lean}`N` and the coordinates of {lean}`y` lie in $`D_y^{-1}\mathbb{Z}` with numerators at most
$`N_y`, then the coordinates of {lean}`⁅e i, y⁆` lie in $`(D D_y)^{-1}\mathbb{Z}` with numerators at
most $`d N_y N`, where $`d` is the dimension. -/
theorem exists_mul_repr_self_lie_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {y : L} {Dy Ny : ℕ} (hy : ∀ j, ∃ z : ℤ, (Dy : R) * e.repr y j = z ∧ |z| ≤ Ny) (i l : ι) :
    ∃ z : ℤ, (D * Dy : R) * e.repr ⁅e i, y⁆ l = z ∧
      |z| ≤ Fintype.card ι * Ny * N := by
  choose zc hzc hzcN using hc
  choose zy hzy hzyN using hy
  refine ⟨∑ m, zy m * zc i m l, ?_, ?_⟩
  · rw [repr_self_lie, mul_sum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [← hzy, ← hzc]
    ring
  · calc |∑ m, zy m * zc i m l| ≤ ∑ m, |zy m * zc i m l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : ι, (Ny * N : ℤ) := sum_le_sum fun m _ => by
          rw [abs_mul]
          exact mul_le_mul (hzyN m) (hzcN i m l) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = Fintype.card ι * Ny * N := by simp [mul_assoc]

/-- *Brackets in coordinates, with denominators.* If the structure constants of {lean}`e` lie in
$`D^{-1}\mathbb{Z}` with numerators at most {lean}`N`, the coordinates of {lean}`x` lie in
$`D_x^{-1}\mathbb{Z}` with numerators at most $`N_x`, and those of {lean}`y` lie in
$`D_y^{-1}\mathbb{Z}` with numerators at most $`N_y`, then the coordinates of {lean}`⁅x, y⁆` lie in
$`(D D_x D_y)^{-1}\mathbb{Z}` with numerators at most $`d^2 N_x N_y N`, where $`d` is the dimension.
-/
theorem exists_mul_repr_lie_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {x y : L} {Dx Nx Dy Ny : ℕ}
    (hx : ∀ i, ∃ z : ℤ, (Dx : R) * e.repr x i = z ∧ |z| ≤ Nx)
    (hy : ∀ j, ∃ z : ℤ, (Dy : R) * e.repr y j = z ∧ |z| ≤ Ny) (l : ι) :
    ∃ z : ℤ, (D * Dx * Dy : R) * e.repr ⁅x, y⁆ l = z ∧
      |z| ≤ Fintype.card ι ^ 2 * Nx * Ny * N := by
  choose zx hzx hzxN using hx
  choose w hw hwN using fun i => e.exists_mul_repr_self_lie_eq_intCast hc hy i l
  refine ⟨∑ i, zx i * w i, ?_, ?_⟩
  · rw [repr_lie_eq_sum, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← hzx, ← hw]
    ring
  · calc |∑ i, zx i * w i| ≤ ∑ i, |zx i * w i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (Nx * (Fintype.card ι * Ny * N) : ℤ) := sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hzxN i) (hwN i) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = Fintype.card ι ^ 2 * Nx * Ny * N := by simp; ring

/-- *Right-normed brackets in coordinates, with denominators.* If the structure constants of
{lean}`e` lie in $`D^{-1}\mathbb{Z}` with numerators at most {lean}`N`, and every $`v(k)` has
coordinates in $`D_x^{-1}\mathbb{Z}` with numerators at most $`N_x`, then the right-normed bracket
of the $`n` = {lean}`w.length + 1` vectors $`v w_0, \ldots, v w_{n-2}, v i` has coordinates in
$`(D^{n-1} D_x^n)^{-1}\mathbb{Z}` with numerators at most $`(d^2 N)^{n-1} N_x^n`, where $`d` is the
dimension. -/
theorem exists_mul_repr_rightNormedBracket_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {κ : Type*} {v : κ → L} {Dx Nx : ℕ}
    (hv : ∀ k m, ∃ z : ℤ, (Dx : R) * e.repr (v k) m = z ∧ |z| ≤ Nx) (i : κ) (w : List κ)
    (l : ι) :
    ∃ z : ℤ, ((D : R) ^ w.length * (Dx : R) ^ (w.length + 1)) *
        e.repr (TauCeti.rightNormedBracket v i w) l = z ∧
      |z| ≤ ((Fintype.card ι : ℤ) ^ 2 * N) ^ w.length * Nx ^ (w.length + 1) := by
  induction w generalizing l with
  | nil => simpa using hv i l
  | cons j w ih =>
    obtain ⟨z, hz, hzN⟩ := e.exists_mul_repr_lie_eq_intCast hc (hv j)
      (y := TauCeti.rightNormedBracket v i w) (Dy := D ^ w.length * Dx ^ (w.length + 1))
      (Ny := (Fintype.card ι ^ 2 * N) ^ w.length * Nx ^ (w.length + 1))
      (by exact_mod_cast ih) l
    refine ⟨z, ?_, ?_⟩
    · rw [TauCeti.rightNormedBracket_cons, ← hz]
      push_cast
      simp only [List.length_cons]
      ring
    · refine hzN.trans_eq ?_
      push_cast
      simp only [List.length_cons]
      ring

/-- *Right-normed brackets of basis vectors.* If the structure constants of {lean}`e` lie in
$`D^{-1}\mathbb{Z}` with numerators at most {lean}`N`, then the right-normed bracket of the
$`n` = {lean}`w.length + 1` basis vectors $`e w_0, \ldots, e w_{n-2}, e i` has coordinates in
$`(D^{n-1})^{-1}\mathbb{Z}` with numerators at most $`d^{n-2} N^{n-1}`, where $`d` is the dimension.
For $`n = 1` the bound reads $`1`, by truncated subtraction. -/
theorem exists_mul_repr_rightNormedBracket_self_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    (i : ι) (w : List ι) (l : ι) :
    ∃ z : ℤ, (D : R) ^ w.length * e.repr (TauCeti.rightNormedBracket e i w) l = z ∧
      |z| ≤ (Fintype.card ι : ℤ) ^ (w.length - 1) * N ^ w.length := by
  classical
  induction w generalizing l with
  | nil =>
    refine ⟨if l = i then 1 else 0, ?_, ?_⟩
    · simp [repr_self, Finsupp.single_apply, apply_ite (Int.cast : ℤ → R)]
    · split_ifs <;> simp
  | cons j w ih =>
    cases w with
    | nil => simpa [lieStructureConst_def] using hc j i l
    | cons k w =>
      obtain ⟨z, hz, hzN⟩ := e.exists_mul_repr_self_lie_eq_intCast hc
        (y := TauCeti.rightNormedBracket e i (k :: w)) (Dy := D ^ (w.length + 1))
        (Ny := Fintype.card ι ^ w.length * N ^ (w.length + 1))
        (by simpa using ih) j l
      refine ⟨z, ?_, ?_⟩
      · rw [TauCeti.rightNormedBracket_cons, ← hz]
        push_cast
        simp only [List.length_cons]
        ring
      · refine hzN.trans_eq ?_
        push_cast
        simp only [List.length_cons, Nat.add_sub_cancel]
        ring

end Module.Basis
