/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The index form of a based cubic ring

Let $`A` be a commutative $`R`-algebra with a basis $`b = \langle b 0, b 1, b 2\rangle` over $`R`;
for a cubic ring, $`b 0 = 1`. For $`u, v \in A` write $`D_b(u, v)` for the determinant
$`\det_b(1, u, v)` of the coordinate columns of $`1, u, v` in $`b`. The _index form_ of $`b` is the
binary cubic form $`I_b(x, y) = D_b(\xi, \xi^2)` for $`\xi = x \cdot b 1 + y \cdot b 2`, that is
$`1 \land \xi \land \xi^2 = I_b(x, y) \cdot (b 0 \land b 1 \land b 2)` in the top exterior power.
Expanding the trilinear expression gives its coefficients
$`(D(b_1, b_1^2), D(b_2, b_1^2) + 2 D(b_1, b_1b_2), 2 D(b_2, b_1b_2) + D(b_1, b_2^2), D(b_2, b_2^2))`,
which we record as a Mathlib {forward_lean}`Cubic R`, read as $`a x^3 + b x^2 y + c x y^2 + d y^3`.

This is the form through which a cubic ring with a chosen basis determines a binary cubic form.
When $`b 0 = 1`:

* $`I_b` depends only on the images of $`b 1, b 2` in $`A / R \cdot 1`: translating them by scalars
  does not change it ({forward}`Module.Basis.indexForm_eq_of_sub_mem_range`), and $`D_b(u, u^2)` is
  the value of $`I_b` at the coordinates of $`u` along $`b 1, b 2`
  ({forward}`Module.Basis.det_one_sq_eq_indexForm`);
* if $`b'` is another basis with $`b' 0 = 1` whose vectors $`b' 1, b' 2` are congruent modulo
  scalars to the rows of $`\gamma \cdot (b 1, b 2)` for a matrix $`\gamma`, then
  $`\det \gamma = \det_b(b')` ({forward}`Module.Basis.det_eq_of_apply_zero_eq_one`) and
  $`\det \gamma \cdot I_{b'}(x, y) = I_b((x, y) \gamma)`
  ({forward}`Module.Basis.det_mul_indexForm_eq_indexForm`), so $`I_{b'}` is the twisted transform
  $`(\det \gamma)^{-1} I_b((x, y) \gamma)` of $`I_b`. As an identity of coefficients,
  $`\operatorname{polynomialAction}(\gamma, I_b)` is $`\det \gamma \cdot I_{b'}`
  ({forward}`Module.Basis.polynomialAction_indexForm`), and when $`b' 0 = 1` the matrix $`\gamma` is
  invertible with $`I_{b'} = \gamma \cdot I_b` for the twisted action of $`\operatorname{GL}_2(R)`
  ({forward}`Module.Basis.exists_indexForm_eq_smul`); so the index forms of the bases with first
  vector $`1` form one twisted $`\operatorname{GL}_2(R)`-orbit, and every form $`g \cdot I_b` of
  that orbit is the index form of the basis
  $`1, s + g_{00} b 1 + g_{01} b 2, t + g_{10} b 1 + g_{11} b 2`
  ({forward}`Module.Basis.exists_basis_indexForm_eq_smul`);
* transporting $`b` along an algebra isomorphism does not change $`I_b`
  ({forward}`Module.Basis.indexForm_map`);
* over $`\mathbb{Z}`, the subring $`\mathbb{Z}[u]` has index $`|I_b(x, y)|` in $`A`, where $`x, y`
  are the coordinates of $`u` along $`b 1, b 2`
  ({forward}`Module.Basis.index_closure_eq_natAbs_indexForm`). When $`I_b(x, y) = 0` both sides
  vanish: the subring then has infinite index.

The evaluation identity $`D_b(\xi, \xi^2) = I_b(x, y)` holds for every basis
({forward}`Module.Basis.det_one_smul_add_smul_sq`).

## Main definitions

* {forward}`Module.Basis.indexForm`: the index form of a basis indexed by {lean}`Fin 3`.

## References

* B. H. Gross and M. Lucianovic, _On cubic rings and quaternion rings_, J. Number Theory 129
  (2009), 1468–1478, proof of Proposition 2.1 and its footnote.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. 193 (2013), 439–499, proof of Theorem 9.
* W. T. Gan, B. H. Gross and G. Savin, _Fourier coefficients of modular forms on G₂_, Duke Math. J.
  115 (2002), 105–169, Lemma 5.3: the index of $`\mathbb{Z}[\xi]` is the value of the index form.
-/

public section

open Matrix

namespace Module.Basis

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Basis (Fin 3) R A)

/-- In a basis whose first vector is $`1`, the determinant of $`1, u, v` is the $`2 \times 2` minor
of the coordinates of {lean}`u` and {lean}`v` along {lean}`b 1` and {lean}`b 2`. -/
theorem det_vecCons_one (hb : b 0 = 1) (u v : A) :
    b.det ![1, u, v] = b.repr u 1 * b.repr v 2 - b.repr u 2 * b.repr v 1 := by
  rw [det_apply, det_fin_three, ← hb]
  simp only [toMatrix_apply, cons_val_zero, cons_val_one, cons_val, repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne, ne_eq, one_ne_zero, Fin.reduceEq,
    not_false_eq_true, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
  ring

/-- Translating {lean}`u` by a scalar does not change the determinant of $`1, u, u^2` in any basis.
-/
theorem det_one_add_algebraMap_sq (u : A) (c : R) :
    b.det ![1, u + algebraMap R A c, (u + algebraMap R A c) ^ 2] = b.det ![1, u, u ^ 2] := by
  have hsq : (u + algebraMap R A c) ^ 2 = u ^ 2 + (2 * c) • u + c ^ 2 • 1 := by
    simp only [Algebra.algebraMap_eq_smul_one, sq, add_mul, mul_add, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc]
    module
  rw [hsq]
  simp only [det_apply, det_fin_three, toMatrix_apply, Algebra.algebraMap_eq_smul_one,
    map_add, map_smul, add_apply, smul_apply, smul_eq_mul, cons_val_zero,
    cons_val_one, cons_val_two, tail_cons, head_cons]
  ring

/-- In a basis whose first vector is $`1`, the determinant of another such basis {lean}`b'` is the
determinant of the matrix $`\gamma = (\operatorname{repr}_b(b' i)_j)_{i, j \in \{1, 2\}}` expressing
$`b' 1, b' 2` in terms of $`b 1, b 2` modulo scalars. -/
theorem det_eq_of_apply_zero_eq_one (hb : b 0 = 1) {b' : Basis (Fin 3) R A} (hb' : b' 0 = 1) :
    b.det b' = b.repr (b' 1) 1 * b.repr (b' 2) 2 - b.repr (b' 1) 2 * b.repr (b' 2) 1 := by
  rw [← b.det_vecCons_one hb, ← hb']
  congr 1
  ext i
  fin_cases i <;> simp

end Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The *index form* of a basis $`b = \langle b 0, b 1, b 2\rangle` of an {lean}`R`-algebra
{lean}`A`: the binary cubic form $`I_b(x, y) = \det_b(1, \xi, \xi^2)` for
$`\xi = x \cdot b 1 + y \cdot b 2`, recorded by its coefficients
$`a x^3 + b x^2 y + c x y^2 + d y^3` (see {forward}`Module.Basis.det_one_smul_add_smul_sq`). -/
noncomputable def indexForm (b : Basis (Fin 3) R A) : Cubic R where
  a := b.det ![1, b 1, b 1 ^ 2]
  b := b.det ![1, b 2, b 1 ^ 2] + 2 * b.det ![1, b 1, b 1 * b 2]
  c := 2 * b.det ![1, b 2, b 1 * b 2] + b.det ![1, b 1, b 2 ^ 2]
  d := b.det ![1, b 2, b 2 ^ 2]

variable (b : Basis (Fin 3) R A)

@[simp]
theorem indexForm_a : b.indexForm.a = b.det ![1, b 1, b 1 ^ 2] := (rfl)

@[simp]
theorem indexForm_b :
    b.indexForm.b = b.det ![1, b 2, b 1 ^ 2] + 2 * b.det ![1, b 1, b 1 * b 2] := (rfl)

@[simp]
theorem indexForm_c :
    b.indexForm.c = 2 * b.det ![1, b 2, b 1 * b 2] + b.det ![1, b 1, b 2 ^ 2] := (rfl)

@[simp]
theorem indexForm_d : b.indexForm.d = b.det ![1, b 2, b 2 ^ 2] := (rfl)

/-- *Evaluation of the index form.* For $`\xi = x \cdot b 1 + y \cdot b 2`, the determinant of
$`1, \xi, \xi^2` in {lean}`b` is the value $`I_b(x, y)` of the index form of {lean}`b`. -/
theorem det_one_smul_add_smul_sq (x y : R) :
    b.det ![1, x • b 1 + y • b 2, (x • b 1 + y • b 2) ^ 2] =
      b.indexForm.a * x ^ 3 + b.indexForm.b * x ^ 2 * y + b.indexForm.c * x * y ^ 2 +
        b.indexForm.d * y ^ 3 := by
  have hsq : (x • b 1 + y • b 2) ^ 2 =
      x ^ 2 • b 1 ^ 2 + (2 * x * y) • (b 1 * b 2) + y ^ 2 • b 2 ^ 2 := by
    simp only [sq, add_mul, mul_add, smul_mul_smul_comm, mul_comm (b 2) (b 1)]
    module
  rw [hsq]
  simp only [indexForm_a, indexForm_b, indexForm_c, indexForm_d, det_apply, det_fin_three,
    toMatrix_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
  ring

/-- In a basis whose first vector is $`1`, the determinant of $`1, u, u^2` is the value of the
index form at the coordinates of {lean}`u` along {lean}`b 1` and {lean}`b 2`. -/
theorem det_one_sq_eq_indexForm (hb : b 0 = 1) (u : A) :
    b.det ![1, u, u ^ 2] =
      b.indexForm.a * b.repr u 1 ^ 3 + b.indexForm.b * b.repr u 1 ^ 2 * b.repr u 2 +
        b.indexForm.c * b.repr u 1 * b.repr u 2 ^ 2 + b.indexForm.d * b.repr u 2 ^ 3 := by
  have hu : u = (b.repr u 1 • b 1 + b.repr u 2 • b 2) + algebraMap R A (b.repr u 0) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [Fin.sum_univ_three, hb, Algebra.algebraMap_eq_smul_one]
    abel
  conv_lhs => rw [hu]
  rw [det_one_add_algebraMap_sq, det_one_smul_add_smul_sq]

/-- *Change of basis for the index form.* Let {lean}`b` and {lean}`b'` be bases with
{lean}`b 0 = 1`, and let $`\gamma = (\operatorname{repr}_b(b' i)_j)_{i, j \in \{1, 2\}}`, so that
$`b' 1, b' 2` are the rows of $`\gamma \cdot (b 1, b 2)` modulo scalars. Then
$`\det_b(b') \cdot I_{b'}(x, y) = I_b((x, y) \gamma)`. When also {lean}`b' 0 = 1`,
$`\det_b(b') = \det \gamma` ({name}`Module.Basis.det_eq_of_apply_zero_eq_one`), so $`I_{b'}` is the
twisted transform $`(\det \gamma)^{-1} I_b((x, y) \gamma)` of $`I_b`. -/
theorem det_mul_indexForm_eq_indexForm (hb : b 0 = 1) (b' : Basis (Fin 3) R A) (x y : R) :
    b.det b' * (b'.indexForm.a * x ^ 3 + b'.indexForm.b * x ^ 2 * y +
        b'.indexForm.c * x * y ^ 2 + b'.indexForm.d * y ^ 3) =
      b.indexForm.a * (x * b.repr (b' 1) 1 + y * b.repr (b' 2) 1) ^ 3 +
        b.indexForm.b * (x * b.repr (b' 1) 1 + y * b.repr (b' 2) 1) ^ 2 *
          (x * b.repr (b' 1) 2 + y * b.repr (b' 2) 2) +
        b.indexForm.c * (x * b.repr (b' 1) 1 + y * b.repr (b' 2) 1) *
          (x * b.repr (b' 1) 2 + y * b.repr (b' 2) 2) ^ 2 +
        b.indexForm.d * (x * b.repr (b' 1) 2 + y * b.repr (b' 2) 2) ^ 3 := by
  rw [← det_one_smul_add_smul_sq, ← smul_eq_mul, ← smul_apply,
    ← AlternatingMap.eq_smul_basis_det, det_one_sq_eq_indexForm b hb]
  simp

/-- Polarized form of {name}`Module.Basis.det_one_sq_eq_indexForm`: substituting the coordinates of
$`u, v` along $`b 1, b 2` into $`I_b` gives the binary cubic form $`D_b(\xi, \xi^2)` of
$`\xi = x u + y v`, coefficient by coefficient. -/
private theorem polynomialAction_indexForm_aux (hb : b 0 = 1) (u v : A) :
    Cubic.polynomialAction !![b.repr u 1, b.repr u 2; b.repr v 1, b.repr v 2] b.indexForm =
      ⟨b.det ![1, u, u ^ 2], b.det ![1, v, u ^ 2] + 2 * b.det ![1, u, u * v],
        2 * b.det ![1, v, u * v] + b.det ![1, u, v ^ 2], b.det ![1, v, v ^ 2]⟩ := by
  have hexp (w : A) : w = algebraMap R A (b.repr w 0) + b.repr w 1 • b 1 + b.repr w 2 • b 2 := by
    conv_lhs => rw [← b.sum_repr w]
    rw [Fin.sum_univ_three, hb, Algebra.algebraMap_eq_smul_one]
  have h1 : b.repr 1 = Finsupp.single 0 1 := by rw [← hb, repr_self]
  -- expand `u` and `v` in `b` and compare coordinates
  conv_rhs => rw [hexp u, hexp v]
  ext <;>
  simp only [Cubic.polynomialAction_a, Cubic.polynomialAction_b, Cubic.polynomialAction_c,
    Cubic.polynomialAction_d, indexForm_a, indexForm_b, indexForm_c, indexForm_d,
    b.det_vecCons_one hb, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Algebra.algebraMap_eq_smul_one, one_mul, mul_one, mul_comm (b 2) (b 1), map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul, h1, repr_self, Finsupp.single_apply] <;>
  simp <;> ring

/-- *Change of basis for the index form, coefficientwise.* Let {lean}`b` be a basis with
{lean}`b 0 = 1`, let {lean}`b'` be any basis, and let
$`\gamma = (\operatorname{repr}_b(b' i)_j)_{i, j \in \{1, 2\}}`. Then the substitution
$`I_b((x, y) \gamma)` is $`\det_b(b') \cdot I_{b'}` as a binary cubic form. Unlike its pointwise
form {name}`Module.Basis.det_mul_indexForm_eq_indexForm`, this determines the coefficients over
every commutative ring, including finite ones. -/
theorem polynomialAction_indexForm (hb : b 0 = 1) (b' : Basis (Fin 3) R A) :
    Cubic.polynomialAction
        !![b.repr (b' 1) 1, b.repr (b' 1) 2; b.repr (b' 2) 1, b.repr (b' 2) 2] b.indexForm =
      ⟨b.det b' * b'.indexForm.a, b.det b' * b'.indexForm.b, b.det b' * b'.indexForm.c,
        b.det b' * b'.indexForm.d⟩ := by
  have hdet (v : Fin 3 → A) : b.det b' * b'.det v = b.det v := by
    conv_rhs => rw [AlternatingMap.eq_smul_basis_det b' b.det]
    rw [smul_apply, smul_eq_mul]
  rw [polynomialAction_indexForm_aux b hb]
  simp only [indexForm_a, indexForm_b, indexForm_c, indexForm_d, mul_add,
    mul_left_comm (b.det b') 2, hdet]

/-- *Bases with first vector $`1` have index forms in one twisted $`\operatorname{GL}_2(R)`-orbit.*
If {lean}`b` and {lean}`b'` both have first vector $`1`, the matrix
$`\gamma = (\operatorname{repr}_b(b' i)_j)_{i, j \in \{1, 2\}}` expressing $`b' 1, b' 2` in terms of
$`b 1, b 2` modulo scalars is invertible, and $`I_{b'} = \gamma \cdot I_b` for the twisted action
$`(\gamma \cdot f)(x, y) = \det(\gamma)^{-1} f((x, y) \gamma)`. -/
theorem exists_indexForm_eq_smul (hb : b 0 = 1) {b' : Basis (Fin 3) R A} (hb' : b' 0 = 1) :
    ∃ g : GL (Fin 2) R,
      (g : Matrix (Fin 2) (Fin 2) R) =
          !![b.repr (b' 1) 1, b.repr (b' 1) 2; b.repr (b' 2) 1, b.repr (b' 2) 2] ∧
        b'.indexForm = g • b.indexForm := by
  set M : Matrix (Fin 2) (Fin 2) R :=
    !![b.repr (b' 1) 1, b.repr (b' 1) 2; b.repr (b' 2) 1, b.repr (b' 2) 2]
  have hdet : M.det = b.det b' := by
    rw [det_fin_two_of, b.det_eq_of_apply_zero_eq_one hb hb']
  let g : GL (Fin 2) R := GeneralLinearGroup.mk'' M (hdet ▸ b.isUnit_det b')
  have hg : (g : Matrix (Fin 2) (Fin 2) R) = M := GeneralLinearGroup.val_mk'' _ _
  have hgdet : (GeneralLinearGroup.det g : R) = b.det b' := by
    rw [GeneralLinearGroup.val_det_apply, hg, hdet]
  refine ⟨g, hg, ?_⟩
  rw [Cubic.smul_eq_polynomialAction, hg, polynomialAction_indexForm b hb, ← hgdet]
  ext <;> exact (Units.inv_mul_cancel_left _ _).symm

/-- *Every form in the twisted orbit of an index form is an index form.* Let {lean}`b` be a basis
with {lean}`b 0 = 1`, let $`g \in \operatorname{GL}_2(R)` and $`s, t \in R`. Then $`1`,
$`s + g_{00} b 1 + g_{01} b 2` and $`t + g_{10} b 1 + g_{11} b 2` form a basis of {lean}`A`, and its
index form is $`g \cdot I_b`. -/
theorem exists_basis_indexForm_eq_smul (hb : b 0 = 1) (g : GL (Fin 2) R) (s t : R) :
    ∃ b' : Basis (Fin 3) R A, b' 0 = 1 ∧
      b' 1 = algebraMap R A s + (g : Matrix (Fin 2) (Fin 2) R) 0 0 • b 1 +
        (g : Matrix (Fin 2) (Fin 2) R) 0 1 • b 2 ∧
      b' 2 = algebraMap R A t + (g : Matrix (Fin 2) (Fin 2) R) 1 0 • b 1 +
        (g : Matrix (Fin 2) (Fin 2) R) 1 1 • b 2 ∧
      b'.indexForm = g • b.indexForm := by
  set M := (g : Matrix (Fin 2) (Fin 2) R)
  set v : Fin 3 → A := ![1, algebraMap R A s + M 0 0 • b 1 + M 0 1 • b 2,
    algebraMap R A t + M 1 0 • b 1 + M 1 1 • b 2]
  have hdet : b.det v = M.det := by
    rw [b.det_vecCons_one hb, det_fin_two]
    simp [repr_algebraMap hb]
  have hu : IsUnit (b.det v) := by
    rw [hdet, ← GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 hu
  set b' := Basis.mk hli hsp.ge
  have hb' (i : Fin 3) : b' i = v i := Basis.mk_apply _ _ i
  refine ⟨b', hb' 0, hb' 1, hb' 2, ?_⟩
  obtain ⟨g', hg', hI⟩ := b.exists_indexForm_eq_smul hb (b' := b') (hb' 0)
  have : g' = g := by
    ext i j
    rw [hg']
    fin_cases i <;> fin_cases j <;> simp [hb', v, M, repr_algebraMap hb]
  rw [hI, this]

/-- The index form does not change when the basis is transported along an algebra
isomorphism. -/
@[simp]
theorem indexForm_map {B : Type*} [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (b.map e.toLinearEquiv).indexForm = b.indexForm := by
  have h (u v : A) : e.toLinearEquiv.symm ∘ ![1, e u, e v] = ![1, u, v] := by
    funext i
    fin_cases i <;> simp
  ext <;> simp only [indexForm_a, indexForm_b, indexForm_c, indexForm_d, det_map, map_apply,
    AlgEquiv.toLinearEquiv_apply, ← map_pow, ← map_mul, h]

/-- *The index form is invariant under translation by scalars.* If {lean}`b` and {lean}`b'` both
have first vector $`1` and {lean}`b' 1 - b 1`, {lean}`b' 2 - b 2` are scalars, then {lean}`b` and
{lean}`b'` have the same index form. -/
theorem indexForm_eq_of_sub_mem_range (hb : b 0 = 1) {b' : Basis (Fin 3) R A} (hb' : b' 0 = 1)
    (h₁ : b' 1 - b 1 ∈ (algebraMap R A).range) (h₂ : b' 2 - b 2 ∈ (algebraMap R A).range) :
    b'.indexForm = b.indexForm := by
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨s, hs⟩ := h₂
  rw [eq_sub_iff_add_eq, add_comm] at hr hs
  -- `b'.det = b.det` since the change of basis is unitriangular
  have hdet : b'.det = b.det := det_eq_det_of_det_eq_one <| by
    rw [b.det_eq_of_apply_zero_eq_one hb hb', ← hr, ← hs]
    simp [Algebra.algebraMap_eq_smul_one, ← hb]
  have h1 : b.repr 1 = Finsupp.single 0 1 := by rw [← hb, repr_self]
  ext <;> simp [hdet, b.det_vecCons_one hb, ← hr, ← hs, Algebra.algebraMap_eq_smul_one, sq,
    add_mul, mul_add, h1] <;> ring

/-- *The index of $`\mathbb{Z}[u]` is the value of the index form.* Let {lean}`b` be a
$`\mathbb{Z}`-basis of a commutative ring {lean}`A` with {lean}`b 0 = 1`, and let $`u \in A` have
coordinates $`x, y` along $`b 1, b 2`. Then the subring $`\mathbb{Z}[u]` has index $`|I_b(x, y)|` in
{lean}`A`. When $`I_b(x, y) = 0` the subring has infinite index, which {name}`AddSubgroup.index`
records as $`0`. -/
theorem index_closure_eq_natAbs_indexForm (b : Basis (Fin 3) ℤ A) (hb : b 0 = 1) (u : A) :
    (Subring.closure {u}).toAddSubgroup.index =
      (b.indexForm.a * b.repr u 1 ^ 3 + b.indexForm.b * b.repr u 1 ^ 2 * b.repr u 2 +
        b.indexForm.c * b.repr u 1 * b.repr u 2 ^ 2 + b.indexForm.d * b.repr u 2 ^ 3).natAbs := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : Subalgebra.toSubmodule (Algebra.adjoin ℤ {u}) =
      LinearMap.range (b.constr ℤ ![1, u, u ^ 2]) := by
    rw [TauCeti.Algebra.toSubmodule_adjoin_singleton_eq_span_range_pow, constr_range,
      finrank_eq_card_basis b, Fintype.card_fin]
    congr
    funext i
    fin_cases i <;> simp [sq]
  -- `ℤ[u]` is both the subring generated by `u` and the `ℤ`-subalgebra generated by `u`
  have hclosure : (Subring.closure {u}).toAddSubgroup =
      (LinearMap.range (b.constr ℤ ![1, u, u ^ 2])).toAddSubgroup := by
    refine SetLike.ext' ?_
    rw [Submodule.coe_toAddSubgroup, ← hspan, Subalgebra.coe_toSubmodule, Algebra.adjoin_int]
    exact Set.ext fun _ ↦ mem_subalgebraOfSubring.symm
  have hmat : LinearMap.toMatrix b b (b.constr ℤ ![1, u, u ^ 2]) = b.toMatrix ![1, u, u ^ 2] := by
    ext
    rw [LinearMap.toMatrix_apply, toMatrix_apply, constr_basis]
  rw [hclosure, LinearMap.index_range_eq_natAbs_det_toMatrix b b, hmat, ← det_apply,
    det_one_sq_eq_indexForm b hb]

end Module.Basis
