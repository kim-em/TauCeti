/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.Coxeter.Length
public import TauCeti.GroupTheory.Coxeter.Matrix
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard geometric representation of a Coxeter system

Let $`cs` (of type {name}`CoxeterSystem` $`M` $`W`) be a Coxeter system with Coxeter matrix $`M` (of
type {name}`CoxeterMatrix` $`B`). This file builds the representation of $`W` that Jacques Tits used
to analyse Coxeter groups: the free real vector space {forward_lean}`B →₀ ℝ` on the index set, with
the $`i`-th basis vector read as the $`i`-th _simple root_ $`\alpha_i`, carries the symmetric
bilinear form

```
B(αᵢ, αᵢ') = -cos (π / M i i'),
```

and $`W` acts with the $`i`-th simple reflection acting as the orthogonal reflection
$`v \mapsto v - 2 B(\alpha_i, v) \alpha_i` in the hyperplane $`B(\alpha_i, \cdot) = 0`. Mathlib's
convention that an entry {forward_lean (ns := CoxeterMatrix)}`M i i' = 0` stands for $`\infty` is
exactly right here: $`\pi / 0` is $`0` in Lean, so such a pair contributes $`-\cos 0 = -1`, the
degenerate Gram matrix of a pair of parallel walls. The diagonal entries are $`-\cos \pi = 1`, so
every simple root is a unit vector.

## What this file is for

The Coxeter relations hold in this representation, which is what makes the action exist; but the
point of building it is the _converse_ divisibility that comes out of it. The defining relations of
a Coxeter group give only $`\operatorname{orderOf}(s(i) \cdot s(i')) \mid M(i, i')`
({name}`CoxeterSystem.simple_mul_simple_pow`), and a presentation can a priori collapse. Restricting
the action to the plane spanned by two simple roots computes the order on the nose: that plane is
Euclidean as soon as {forward_lean (ns := CoxeterMatrix)}`M i i'` is finite and at least two, the
two reflections compose to the rotation through $`2 \pi / M i i'`, and a rotation through
$`2 \pi / m` has order exactly $`m`. When {forward_lean (ns := CoxeterMatrix)}`M i i' = 0` the plane
is degenerate and the composite is a shear, of infinite order. So

```leanTerm
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i i' : B) =>
  orderOf (cs.simple i * cs.simple i') = M i i'
```

uniformly in $`i` and $`i'`, with $`0` read as $`\infty`
({forward}`CoxeterSystem.orderOf_simple_mul_simple`). A further collapse is ruled out at the same
time: distinct indices give distinct simple reflections.

Exactness, not just divisibility, is what a braid move needs. The braid move at $`(i, i')` rewrites
the alternating word $`s i s i' s i \cdots` of length {forward_lean (ns := CoxeterMatrix)}`M i i'`
into the alternating word of the same length that starts with $`s(i')`, and the induction step of
*Matsumoto's theorem* needs those words to be reduced. Were
$`\operatorname{orderOf}(s(i) \cdot s(i'))` a proper divisor $`d` of
{forward_lean (ns := CoxeterMatrix)}`M i i'`, the alternating word of length $`2 \cdot d` would
already be trivial and the length-{forward_lean (ns := CoxeterMatrix)}`M i i'` one would not be
reduced.

## The route

Everything rests on one two-dimensional computation. In the coordinates $`\alpha_i, \alpha_i'` the
composite $`\sigma_i \sigma_i'` of the two simple reflections has matrix
$`\begin{pmatrix} 4 c^2 - 1 & -(2 c) \\ 2 c & -1 \end{pmatrix}` with $`c = \cos(\pi / M(i, i'))`, of
determinant one and trace $`2 \cos(2 \pi / M(i, i'))`; an induction on the exponent, whose step is
the pair of addition formulas for $`\cos` and $`\sin`, turns its $`k`-th power into the rotation
matrix through $`2 k \pi / M i i'` written in those coordinates. Two consequences are read off. At
{forward_lean (ns := CoxeterMatrix)}`k = M i i'` the angle is $`2 \pi` and both simple roots are
fixed; since the Gram matrix of the two simple roots is invertible, the plane splits off its
orthogonal complement -- on which the composite is the identity, both reflections fixing it -- so
the braid relation holds on the whole space. And $`\sigma_i \sigma_i'` can fix the first simple root
only if the angle $`2 k \pi / M i i'` is a multiple of $`2 \pi`, which pins the order down.

The second simple root is handled without a second induction: $`\sigma_i' \sigma_i` is the inverse
of $`\sigma_i \sigma_i'`, and the two commute, so the first computation with the indices exchanged
transfers.

## Main results

* {forward}`CoxeterMatrix.geometricForm`: *the canonical bilinear form* of a Coxeter matrix, with
  {forward}`CoxeterMatrix.geometricForm_single_single` its Gram matrix and
  {forward}`CoxeterMatrix.geometricForm_comm` its symmetry, and
  {forward}`CoxeterMatrix.geometricForm_eq_zero_of_eq_two` the orthogonality of vectors whose
  supports are joined only by entries $`2`.
* {forward}`CoxeterMatrix.geometricReflection`: *the simple reflections*, with
  {forward}`CoxeterMatrix.geometricReflection_mul_self` saying that they are involutions,
  {forward}`CoxeterMatrix.geometricReflection_apply_single_self` that the $`i`-th one negates the
  $`i`-th simple root, and {forward}`CoxeterMatrix.geometricForm_geometricReflection` that they are
  orthogonal for the canonical form.
* {forward}`CoxeterMatrix.geometricForm_mapDomain_mapDomain` and
  {forward}`CoxeterMatrix.mapDomain_geometricReflection`: *a map of index types along which the
  Coxeter matrices agree* carries the canonical form to the canonical form and intertwines the
  simple reflections.
* {forward}`CoxeterMatrix.geometricForm_restrict`: *the canonical form of a restriction*
  ({name}`CoxeterMatrix.restrict`) is the pullback of the canonical form along extension by zero.
* {forward}`CoxeterMatrix.isLiftable_geometricReflection`: *the simple reflections satisfy the
  Coxeter relations*, so they lift along {name}`CoxeterSystem.lift`.
* {forward}`CoxeterSystem.geometricRepresentation`: *the standard geometric representation*, with
  {forward}`CoxeterSystem.geometricRepresentation_simple` its values on the simple reflections and
  {forward}`CoxeterSystem.geometricForm_geometricRepresentation` its orthogonality.
* {forward}`CoxeterMatrix.pow_geometricReflection_mul_apply_single_of_eq_zero`: *for an entry
  $`\infty` the product of two simple reflections is a shear*: its $`k`-th power moves $`\alpha_i`
  to $`(2 k + 1) \alpha_i + 2 k \alpha_i'`.
* {forward}`CoxeterSystem.simple_mul_simple_pow_eq_one_iff` and
  {forward}`CoxeterSystem.orderOf_simple_mul_simple`: *the entry
  {forward_lean (ns := CoxeterMatrix)}`M i i'` is the exact order of $`s(i) \cdot s(i')`*, not
  merely a multiple of it.
* {forward}`CoxeterSystem.simple_injective`: *distinct indices give distinct simple reflections*.
* {forward}`CoxeterSystem.IsReduced.eq_singleton_of_wordProd_eq_simple`: the only reduced word for a
  simple reflection is its one-letter word. In particular, the chosen reduced word has this form
  ({forward}`CoxeterSystem.reducedWord_simple`).

## What is not proved here

Tits' theorem proper -- that the geometric representation is _faithful_, so that a Coxeter group is
a reflection group -- is a strictly stronger statement, proved by the "root bookkeeping" argument
that tracks which simple roots a reduced word makes negative. It is proved in
{module -checked}`TauCeti.GroupTheory.Coxeter.Geometric.Sign`, and none of the results above needs
it: the exact order of a product of two simple reflections only needs the representation to be
nontrivial on a single rank-two plane.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Springer (2002), Ch. V, Section 4.3.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, CUP (1990), Section 5.3.
-/

public section

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The canonical bilinear form -/

/-- *The canonical bilinear form of a Coxeter matrix* on the free real vector space on the index
set: the symmetric form whose Gram matrix in the basis of simple roots has entries
$`-\cos(\pi / M(i, i'))`. The diagonal entries are $`-\cos \pi = 1`, and a pair of indices with no
relation between them ({forward_lean}`M i i' = 0`, read as $`\infty`) contributes $`-\cos 0 = -1`.
-/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

/-- *The Gram matrix of the canonical form* in the basis of simple roots. -/
@[simp]
theorem geometricForm_single_single (i i' : B) (a b : ℝ) :
    M.geometricForm (Finsupp.single i a) (Finsupp.single i' b) =
      a * b * -cos (π / M i i') := by
  simp only [geometricForm, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The diagonal entries of the canonical form are $`1`, the Coxeter matrix having $`1` on its
diagonal and $`-\cos \pi` being $`1`. -/
theorem geometricForm_single_self (i : B) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single i 1) = 1 := by
  simp

/-- *The canonical form is symmetric*, the Coxeter matrix being symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) : M.geometricForm u v = M.geometricForm v u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | single i' b =>
      rw [geometricForm_single_single, geometricForm_single_single, M.symmetric i i']
      ring

/-- *Vectors whose supports are joined only by entries $`2` are orthogonal* for the canonical
form: each Gram entry between them is $`-\cos (\pi / 2) = 0`. -/
theorem geometricForm_eq_zero_of_eq_two {x y : B →₀ ℝ}
    (h : ∀ i ∈ x.support, ∀ j ∈ y.support, M i j = 2) : M.geometricForm x y = 0 := by
  have hx : M.geometricForm x = x.sum fun i a ↦ a • M.geometricForm (Finsupp.single i 1) := by
    conv_lhs => rw [← x.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, Finsupp.smul_single_one]
  rw [hx, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [LinearMap.smul_apply, ← y.sum_single, map_finsuppSum, Finsupp.sum]
  rw [Finset.sum_eq_zero fun j hj ↦ ?_, smul_zero]
  rw [geometricForm_single_single, h i hi j hj]
  norm_num

/-! ### The simple reflections -/

/-- *The simple reflection of the geometric representation* attached to an index {lean}`i`: the
reflection $`v \mapsto v - 2 B(\alpha_i, v) \alpha_i` of the free real vector space on the index set
in the hyperplane orthogonal to the {lean}`i`-th simple root $`\alpha_i`, for the canonical form
{lean}`B`. -/
noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • M.geometricForm (Finsupp.single i 1))

/-- *The reflection formula* $`v \mapsto v - 2 B(\alpha_i, v) \alpha_i`. -/
@[simp]
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    M.geometricReflection i v =
      v - (2 * M.geometricForm (Finsupp.single i 1) v) • Finsupp.single i 1 := by
  simp [geometricReflection, LinearMap.toSpanSingleton_apply]

/-- *The {lean}`i`-th simple reflection negates the {lean}`i`-th simple root.* -/
theorem geometricReflection_apply_single_self (i : B) :
    M.geometricReflection i (Finsupp.single i 1) = -Finsupp.single i (1 : ℝ) := by
  rw [geometricReflection_apply, geometricForm_single_self]
  module

/-- A simple reflection on the plane of two simple roots, in their specified order. -/
theorem geometricReflection_apply_pair (i j : B) (a b : ℝ) :
    M.geometricReflection i (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (2 * cos (π / M i j) * b - a) • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  simp only [geometricReflection_apply, map_add, map_smul, geometricForm_single_single,
    diagonal, Nat.cast_one, div_one, cos_pi]
  module

/-- *A simple reflection changes only the coefficient of its own simple root.* -/
theorem geometricReflection_apply_apply_of_ne {i j : B} (h : j ≠ i) (v : B →₀ ℝ) :
    M.geometricReflection i v j = v j := by
  simp [h.symm]

/-- A vector orthogonal to the {lean}`i`-th simple root is fixed by the {lean}`i`-th simple
reflection. -/
theorem geometricReflection_apply_of_eq_zero {i : B} {v : B →₀ ℝ}
    (h : M.geometricForm (Finsupp.single i 1) v = 0) : M.geometricReflection i v = v := by
  simp [h]

/-- *The simple reflections are involutions.* -/
theorem geometricReflection_mul_self (i : B) :
    M.geometricReflection i * M.geometricReflection i = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_apply_eq_comp, one_apply_eq_self, geometricReflection_apply, map_sub,
    map_smul, geometricForm_single_self]
  module

/-- *The simple reflections preserve the canonical form*, so the geometric representation is
orthogonal for it. -/
theorem geometricForm_geometricReflection (i : B) (u v : B →₀ ℝ) :
    M.geometricForm (M.geometricReflection i u) (M.geometricReflection i v) =
      M.geometricForm u v := by
  simp only [geometricReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, geometricForm_single_self,
    M.geometricForm_comm (Finsupp.single i 1) u]
  ring

/-! ### Maps of index types -/

section MapDomain

variable {M} {B' : Type*} {M' : CoxeterMatrix B'} {f : B → B'}

/-- *The canonical forms are compatible with a map of index types* along which the Coxeter
matrices agree: the induced map of free real vector spaces is an isometry. -/
theorem geometricForm_mapDomain_mapDomain (hf : ∀ i j, M i j = M' (f i) (f j))
    (u v : B →₀ ℝ) :
    M'.geometricForm (u.mapDomain f) (v.mapDomain f) = M.geometricForm u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [Finsupp.mapDomain_add, map_add, h₁, h₂]
    | single j b => simp [Finsupp.mapDomain_single, hf]

/-- *The simple reflections are intertwined by a map of index types* along which the Coxeter
matrices agree: the induced map sends the {lean}`i`-th simple reflection to the {lean}`f i`-th one.
-/
theorem mapDomain_geometricReflection (hf : ∀ i j, M i j = M' (f i) (f j)) (i : B)
    (v : B →₀ ℝ) :
    (M.geometricReflection i v).mapDomain f =
      M'.geometricReflection (f i) (v.mapDomain f) := by
  have hform := geometricForm_mapDomain_mapDomain hf (Finsupp.single i 1) v
  rw [Finsupp.mapDomain_single] at hform
  rw [geometricReflection_apply, geometricReflection_apply, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hform]

end MapDomain

/-- *The canonical form of a restriction* is the pullback of the canonical form along extension
by zero, which sends the simple root of $`i \in J` to the simple root of $`i`. -/
theorem geometricForm_restrict (J : Set B) (u v : J →₀ ℝ) :
    (M.restrict J).geometricForm u v =
      M.geometricForm (u.mapDomain Subtype.val) (v.mapDomain Subtype.val) :=
  (geometricForm_mapDomain_mapDomain (fun _ _ ↦ M.restrict_apply J _ _) u v).symm

/-! ### The rank-two computation -/

section RankTwo

variable (i i' : B)

/-- *One step of the rotation.* On the plane spanned by the two simple roots $`\alpha_i` and
$`\alpha_i'`, the composite of the two simple reflections acts by the matrix
$`\begin{pmatrix} 4 c^2 - 1 & -(2 c) \\ 2 c & -1 \end{pmatrix}` of determinant one, where
$`c = \cos(\pi / M(i, i'))`. For the degenerate instance $`i = i'` the two coordinates coincide and
the formula still holds, both sides then being the identity. -/
private theorem geometricReflection_mul_apply (x y : ℝ) :
    (M.geometricReflection i * M.geometricReflection i')
        (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ)) =
      ((4 * cos (π / M i i') ^ 2 - 1) * x - 2 * cos (π / M i i') * y) •
          Finsupp.single i (1 : ℝ) +
        (2 * cos (π / M i i') * x - y) • Finsupp.single i' (1 : ℝ) := by
  rw [mul_apply_eq_comp, add_comm (x • _), M.geometricReflection_apply_pair i' i,
    add_comm (_ • Finsupp.single i' 1), M.geometricReflection_apply_pair, M.symmetric i' i]
  module

/-- The composite of the two simple reflections in the other order is its inverse. -/
private theorem geometricReflection_mul_mul_geometricReflection_mul :
    (M.geometricReflection i * M.geometricReflection i') *
        (M.geometricReflection i' * M.geometricReflection i) = 1 := by
  rw [mul_assoc, ← mul_assoc (M.geometricReflection i'), M.geometricReflection_mul_self i',
    one_mul, M.geometricReflection_mul_self i]

/-- A vector orthogonal to both simple roots is fixed by every power of the rotation. -/
private theorem pow_geometricReflection_mul_apply_eq_self {v : B →₀ ℝ}
    (h : M.geometricForm (Finsupp.single i 1) v = 0)
    (h' : M.geometricForm (Finsupp.single i' 1) v = 0) (k : ℕ) :
    ((M.geometricReflection i * M.geometricReflection i') ^ k) v = v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp,
      M.geometricReflection_apply_of_eq_zero h', M.geometricReflection_apply_of_eq_zero h]

/-- The {name}`cos` half of the induction step of
{forward}`CoxeterMatrix.pow_geometricReflection_mul_apply_single`, as an identity of real numbers:
the Pythagorean relation between {lean}`s` and {lean}`c` is what makes it hold. -/
private theorem cos_rotation_step {u w c s : ℝ} (hs : s ≠ 0) (hsc : s ^ 2 = 1 - c ^ 2) :
    (4 * c ^ 2 - 1) * (u + c * (w / s)) - 2 * c * (w / s) =
      u * (2 * c ^ 2 - 1) - w * (2 * s * c) +
        c * ((w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s) := by
  field_simp
  linear_combination (2 * c * w) * hsc

/-- The {name}`sin` half of the induction step of
{forward}`CoxeterMatrix.pow_geometricReflection_mul_apply_single`. -/
private theorem sin_rotation_step {u w c s : ℝ} (hs : s ≠ 0) :
    2 * c * (u + c * (w / s)) - w / s = (w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s := by
  field_simp
  ring

/-- *The rotation formula.* Writing $`\theta = \pi / M i i'`, the {lean}`k`-th power of the
composite of the two simple reflections acts on the first simple root as the rotation through the
angle $`2 k \theta` of the plane the two simple roots span, the plane being Euclidean for the
canonical form as soon as $`\sin \theta \ne 0`. -/
private theorem pow_geometricReflection_mul_apply_single
    (hs : sin (π / M i i') ≠ 0) (k : ℕ) :
    ((M.geometricReflection i * M.geometricReflection i') ^ k) (Finsupp.single i 1) =
      (cos (2 * k * (π / M i i')) +
            cos (π / M i i') * (sin (2 * k * (π / M i i')) / sin (π / M i i'))) •
          Finsupp.single i (1 : ℝ) +
        (sin (2 * k * (π / M i i')) / sin (π / M i i')) • Finsupp.single i' (1 : ℝ) := by
  have hsc := Real.sin_sq (π / M i i')
  induction k with
  | zero => simp
  | succ k ih =>
    have hangle : 2 * ((k : ℝ) + 1) * (π / M i i') =
        2 * k * (π / M i i') + 2 * (π / M i i') := by ring
    rw [pow_succ', mul_apply_eq_comp, ih, M.geometricReflection_mul_apply i i']
    push_cast
    rw [hangle, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
      cos_rotation_step hs hsc, sin_rotation_step hs]

/-- At {forward_lean}`k = M i i'` the angle $`2 k \theta` is $`2 \pi`, so the rotation returns the
first simple root. -/
private theorem pow_geometricReflection_mul_apply_single_left
    (hs : sin (π / M i i') ≠ 0) (hm : (M i i' : ℝ) ≠ 0) :
    ((M.geometricReflection i * M.geometricReflection i') ^ M i i') (Finsupp.single i 1) =
      Finsupp.single i (1 : ℝ) := by
  have hangle : 2 * (M i i' : ℝ) * (π / M i i') = 2 * π := by field_simp
  rw [M.pow_geometricReflection_mul_apply_single i i' hs, hangle, Real.cos_two_pi,
    Real.sin_two_pi]
  simp

/-- The same for the second simple root, by the inverse rotation with the indices exchanged. -/
private theorem pow_geometricReflection_mul_apply_single_right
    (hs : sin (π / M i i') ≠ 0) (hm : (M i i' : ℝ) ≠ 0) :
    ((M.geometricReflection i * M.geometricReflection i') ^ M i i') (Finsupp.single i' 1) =
      Finsupp.single i' (1 : ℝ) := by
  have hsym : M i' i = M i i' := M.symmetric i' i
  have hswap := M.pow_geometricReflection_mul_apply_single_left i' i (by rwa [hsym]) (by rwa [hsym])
  rw [hsym] at hswap
  have hinv := LinearMap.congr_fun (pow_mul_pow_eq_one (M i i')
    (M.geometricReflection_mul_mul_geometricReflection_mul i i')) (Finsupp.single i' 1)
  rwa [mul_apply_eq_comp, hswap, one_apply_eq_self] at hinv

/-- *The braid relation in the geometric representation*, for a finite Coxeter-matrix entry at least
two: the rotation through $`2 \pi / M i i'` has order dividing {lean}`M i i'`. The plane spanned by
the two simple roots is Euclidean, so it splits off its orthogonal complement, on which the rotation
is the identity. -/
private theorem geometricReflection_mul_pow_eq_one (hm : 2 ≤ M i i') :
    (M.geometricReflection i * M.geometricReflection i') ^ M i i' = 1 := by
  have hm0 : (M i i' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : sin (π / M i i') ≠ 0 :=
    (TauCeti.sin_pi_div_pos (by exact_mod_cast hm : (1 : ℝ) < M i i')).ne'
  have hden : (1 : ℝ) - cos (π / M i i') ^ 2 ≠ 0 := by
    rw [← Real.sin_sq]
    exact pow_ne_zero 2 hs
  refine LinearMap.ext fun v ↦ ?_
  rw [one_apply_eq_self]
  -- split `v` into a vector of the plane of the two simple roots and one orthogonal to both
  obtain ⟨x, y, hx, hy⟩ :
      ∃ x y : ℝ,
        M.geometricForm (Finsupp.single i 1)
            (v - (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ))) = 0 ∧
        M.geometricForm (Finsupp.single i' 1)
            (v - (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ))) = 0 := by
    refine ⟨(M.geometricForm (Finsupp.single i 1) v +
        cos (π / M i i') * M.geometricForm (Finsupp.single i' 1) v) /
          (1 - cos (π / M i i') ^ 2),
      (M.geometricForm (Finsupp.single i' 1) v +
        cos (π / M i i') * M.geometricForm (Finsupp.single i 1) v) /
          (1 - cos (π / M i i') ^ 2), ?_, ?_⟩ <;>
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, geometricForm_single_single,
        CoxeterMatrix.diagonal, Nat.cast_one, div_one, Real.cos_pi, M.symmetric i' i]
      field_simp
      ring
  -- the orthogonal part is fixed by every power, the planar part by the `M i i'`-th one
  rw [← sub_add_cancel v (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ)),
    map_add, M.pow_geometricReflection_mul_apply_eq_self i i' hx hy, map_add, map_smul, map_smul,
    M.pow_geometricReflection_mul_apply_single_left i i' hs hm0,
    M.pow_geometricReflection_mul_apply_single_right i i' hs hm0]

/-- *The parabolic rotation formula.* When {lean}`M i i' = 0`, read as $`\infty`, the plane spanned
by the two simple roots carries a degenerate form and the rotation is a shear: its {lean}`k`-th
power moves the first simple root $`\alpha_i` to $`(2 k + 1) \alpha_i + 2 k \alpha_i'`, shifting it
by $`2 k` times the sum of the two roots. -/
theorem pow_geometricReflection_mul_apply_single_of_eq_zero (h : M i i' = 0) (k : ℕ) :
    ((M.geometricReflection i * M.geometricReflection i') ^ k) (Finsupp.single i 1) =
      (2 * k + 1 : ℝ) • Finsupp.single i (1 : ℝ) + (2 * k : ℝ) • Finsupp.single i' (1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, M.geometricReflection_mul_apply i i']
    simp only [h, Nat.cast_zero, div_zero, Real.cos_zero]
    push_cast
    module

/-- *The Coxeter-matrix entry is the exact order of the rotation* in the geometric
representation: the composite of two simple reflections is killed by an exponent exactly when
that exponent is a multiple of the corresponding entry. The divisibility that the defining
relations of a Coxeter group give is only one half of this. -/
private theorem pow_geometricReflection_mul_eq_one_iff (n : ℕ) :
    (M.geometricReflection i * M.geometricReflection i') ^ n = 1 ↔ M i i' ∣ n := by
  refine ⟨fun hR ↦ ?_, fun hdvd ↦ ?_⟩
  · rcases eq_or_ne i i' with rfl | hne
    · rw [M.diagonal i]
      exact one_dvd n
    -- distinct simple roots are linearly independent, so coordinates can be read off
    have hpair := (LinearIndepOn.pair_iff (fun b : B ↦ Finsupp.single b (1 : ℝ)) hne).1
      ((Finsupp.linearIndependent_single_one (ι := B) (R := ℝ)).linearIndepOn {i, i'})
    rcases Nat.lt_or_ge (M i i') 2 with hlt | hge
    · have hzero : M i i' = 0 := by
        have := M.off_diagonal i i' hne
        omega
      have key := M.pow_geometricReflection_mul_apply_single_of_eq_zero i i' hzero n
      rw [hR, one_apply_eq_self] at key
      obtain ⟨-, h2⟩ := hpair (2 * n) (2 * n) (by linear_combination (norm := module) -key)
      have : (n : ℝ) = 0 := by linarith
      have : n = 0 := by exact_mod_cast this
      simp [hzero, this]
    · have hs : sin (π / M i i') ≠ 0 :=
        (TauCeti.sin_pi_div_pos (by exact_mod_cast hge : (1 : ℝ) < M i i')).ne'
      have key := M.pow_geometricReflection_mul_apply_single i i' hs n
      rw [hR, one_apply_eq_self] at key
      obtain ⟨hc, hsi⟩ := hpair
        (cos (2 * (n : ℝ) * (π / M i i')) +
            cos (π / M i i') * (sin (2 * (n : ℝ) * (π / M i i')) / sin (π / M i i')) - 1)
        (sin (2 * (n : ℝ) * (π / M i i')) / sin (π / M i i'))
        (by linear_combination (norm := module) -key)
      have hsin : sin (2 * (n : ℝ) * (π / M i i')) = 0 := by
        rcases div_eq_zero_iff.1 hsi with h | h
        · exact h
        · exact absurd h hs
      have hcos : cos (2 * (n : ℝ) * (π / M i i')) = 1 := by
        rw [hsi] at hc
        linarith
      exact Int.natCast_dvd_natCast.1
        ((Real.cos_two_mul_pi_div_eq_one_iff_dvd (by omega)).1 (by exact_mod_cast hcos))
  · obtain ⟨k, rfl⟩ := hdvd
    rcases eq_or_ne i i' with rfl | hne
    · rw [M.diagonal i, one_mul, M.geometricReflection_mul_self, one_pow]
    rcases Nat.lt_or_ge (M i i') 2 with hlt | hge
    · have hzero : M i i' = 0 := by
        have := M.off_diagonal i i' hne
        omega
      rw [hzero, zero_mul, pow_zero]
    · rw [pow_mul, M.geometricReflection_mul_pow_eq_one i i' hge, one_pow]

end RankTwo

/-- *The simple reflections of the geometric representation satisfy the Coxeter relations.* -/
theorem isLiftable_geometricReflection : M.IsLiftable M.geometricReflection := fun i i' ↦
  (M.pow_geometricReflection_mul_eq_one_iff i i' (M i i')).2 dvd_rfl

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- *The standard geometric representation of a Coxeter system*: the representation of {lean}`W` on
the free real vector space on the index set in which the $`i`-th simple reflection acts as the
reflection $`v \mapsto v - 2 B(\alpha_i, v) \alpha_i` in the hyperplane orthogonal to the $`i`-th
simple root, for the canonical bilinear form {forward_lean}`B = CoxeterMatrix.geometricForm M`.

The Coxeter relations hold, but for three different reasons. At $`i = i'` the entry is $`1` and the
relation says that a reflection is an involution. For $`i \ne i'` with
{forward_lean (ns := CoxeterMatrix)}`M i i'` nonzero, hence at least two (an off-diagonal entry is
never $`1`), the plane spanned by the two simple roots is Euclidean and the two reflections compose
to the rotation through $`2 \pi / M i i'`, whose {forward_lean (ns := CoxeterMatrix)}`M i i'`-th
power is the identity. For $`i \ne i'` with {forward_lean (ns := CoxeterMatrix)}`M i i' = 0`, read
as $`\infty`, that plane is instead degenerate and the composite is a shear, of infinite order;
there the relation to be checked is the vacuous $`(\sigma_i \sigma_i')^0 = 1`. -/
noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨M.geometricReflection, M.isLiftable_geometricReflection⟩

/-- *Each simple reflection of a Coxeter system acts by its geometric reflection*, the
reflection in the hyperplane orthogonal to the corresponding simple root. -/
@[simp]
theorem geometricRepresentation_simple (i : B) :
    cs.geometricRepresentation (cs.simple i) = M.geometricReflection i :=
  cs.lift_apply_simple M.isLiftable_geometricReflection i

/-- The image of $`\alpha_i` under $`w \cdot s(i)` is the negative of its image under {lean}`w`. -/
theorem geometricRepresentation_mul_simple_single (w : W) (i : B) :
    cs.geometricRepresentation (w * cs.simple i) (Finsupp.single i 1) =
      -cs.geometricRepresentation w (Finsupp.single i 1) := by
  rw [map_mul, mul_apply_eq_comp, geometricRepresentation_simple,
    M.geometricReflection_apply_single_self, map_neg]

/-- *The geometric representation is orthogonal* for the canonical bilinear form. -/
theorem geometricForm_geometricRepresentation (w : W) (u v : B →₀ ℝ) :
    M.geometricForm (cs.geometricRepresentation w u) (cs.geometricRepresentation w v) =
      M.geometricForm u v := by
  induction w using cs.simple_induction generalizing u v with
  | simple i => rw [cs.geometricRepresentation_simple, M.geometricForm_geometricReflection]
  | one => simp
  | mul w w' hw hw' => rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hw, hw']

/-- *The exact relation satisfied by two simple reflections*: the product of two simple
reflections is killed by an exponent exactly when that exponent is a multiple of the
corresponding entry of the Coxeter matrix. One half of this is the defining relation
{name}`CoxeterSystem.simple_mul_simple_pow`; the other half comes from the geometric
representation, in which the product acts on the plane of the two simple roots with exactly this
order. -/
theorem simple_mul_simple_pow_eq_one_iff (i i' : B) (n : ℕ) :
    (cs.simple i * cs.simple i') ^ n = 1 ↔ M i i' ∣ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrep := congrArg cs.geometricRepresentation h
    rw [map_pow, map_mul, geometricRepresentation_simple, geometricRepresentation_simple,
      map_one] at hrep
    exact (M.pow_geometricReflection_mul_eq_one_iff i i' n).1 hrep
  · obtain ⟨k, rfl⟩ := h
    rw [pow_mul, cs.simple_mul_simple_pow, one_pow]

/-- *The entries of the Coxeter matrix are the exact orders of the products of pairs of simple
reflections.* The defining relations give only the divisibility
$`\operatorname{orderOf}(s(i) \cdot s(i')) \mid M(i, i')`; the reverse divisibility comes from the
geometric representation. An entry {lean}`M i i' = 0`, read as $`\infty`, says that the product has
infinite order. -/
theorem orderOf_simple_mul_simple (i i' : B) :
    orderOf (cs.simple i * cs.simple i') = M i i' :=
  Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (cs.simple_mul_simple_pow i i'))
    ((cs.simple_mul_simple_pow_eq_one_iff i i' _).1 (pow_orderOf_eq_one _))

/-- *The simple reflections are pairwise distinct.* -/
theorem simple_injective : Function.Injective cs.simple := fun i i' h ↦
  by_contra fun hne ↦ M.off_diagonal i i' hne <| by
    rw [← cs.orderOf_simple_mul_simple, h, cs.simple_mul_simple_self, orderOf_one]

variable {cs} in
/-- The only reduced expression for a simple reflection is its one-letter word. -/
theorem IsReduced.eq_singleton_of_wordProd_eq_simple {ω : List B} (h : cs.IsReduced ω)
    {i : B} (he : cs.wordProd ω = cs.simple i) : ω = [i] := by
  have hl : ω.length = 1 := by rw [← h.eq, he, cs.length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [cs.wordProd_singleton] at he
  rw [cs.simple_injective he]

/-- The chosen reduced word for a simple reflection is its one-letter word. -/
@[simp]
theorem reducedWord_simple (i : B) : cs.reducedWord (cs.simple i) = [i] :=
  (cs.isReduced_reducedWord _).eq_singleton_of_wordProd_eq_simple (cs.wordProd_reducedWord _)

end CoxeterSystem
