/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Data.Int.SumSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# The bilinear form of a basis

A basis $`b` of a module $`M` over a commutative semiring defines the bilinear form
{name}`Module.Basis.toDual` of $`b`, in which the basis vectors are orthonormal. This file records
that this form is symmetric and nondegenerate, that it is the dot product of coordinates, and that
matching bases up to reindexing transports their forms.

More generally, weights $`w : \iota \to R` define the weighted form
{forward}`Module.Basis.weightedToDual` of $`b` and $`w`, in which the basis vectors are orthogonal
with $`\langle b i, b i\rangle = w i`; the weight $`1` gives {name}`Module.Basis.toDual` of $`b`.
The weighted form is symmetric, a weighted dot product of coordinates, nondegenerate when the
weights are non-zero-divisors and positive definite when they are positive, and the corresponding
facts about {name}`Module.Basis.toDual` of $`b` are its case $`w = 1`.

Over a linearly ordered semiring the form {name}`Module.Basis.toDual` of $`b` is positive definite,
since $`\operatorname{toDual}(b)(x, x)` is the sum of the squares of the coordinates of $`x`. Over
$`\mathbb{Z}` a nonzero square is at least $`1`, so the vectors with
$`\operatorname{toDual}(b)(x, x) = 1` are exactly the $`\pm b i`.

For a finite basis $`b`, the element $`\sum_i b(i) \otimes b(i)` of $`M \otimes M` is the tensor
dual to the form {name}`Module.Basis.toDual` of $`b`: contracting its first factor against
$`\operatorname{toDual}(b)(f)` returns $`f`, and it is the only element of $`M \otimes M` with this
property. Two families $`u` and $`v` indexed by the same finite type as $`b` have
$`\sum_i u(i) \otimes v(i) = \sum_i b(i) \otimes b(i)` exactly when they are dual for
{name}`Module.Basis.toDual` of $`b`, and then both are bases. This is the linear algebra behind the
dual-basis criterion for the Cauchy kernel of the symmetric functions.

## Main definitions

* {forward}`Module.Basis.weightedToDual` of $`b` and $`w`: the bilinear form with
  $`\langle b i, b j\rangle = \delta_{ij} w i`.

## Main results

* {forward}`Module.Basis.weightedToDual_apply`, {forward}`Module.Basis.weightedToDual_apply_left`:
  the basis vectors are orthogonal for the weighted form, with $`\langle b i, b i\rangle = w i`, and
  $`\langle x, b j\rangle = w j x_j`.
* {forward}`Module.Basis.weightedToDual_apply_eq_finsuppSum`: the weighted form is the weighted dot
  product of coordinates.
* {forward}`Module.Basis.isSymm_weightedToDual`,
  {forward}`Module.Basis.nondegenerate_weightedToDual`,
  {forward}`Module.Basis.posDef_toQuadraticMap_weightedToDual`: the weighted form is symmetric,
  nondegenerate for non-zero-divisor weights and positive definite for positive weights.
* {forward}`Module.Basis.toDual_comm`:
  $`\operatorname{toDual}(b)(x, y) = \operatorname{toDual}(b)(y, x)`.
* {forward}`Module.Basis.isSymm_toDual`, {forward}`Module.Basis.nondegenerate_toDual`: the form
  {name}`Module.Basis.toDual` of $`b` is symmetric and nondegenerate.
* {forward}`Module.Basis.toDual_apply_eq_finsuppSum`, {forward}`Module.Basis.toDual_apply_eq_sum`:
  $`\operatorname{toDual}(b)(x, y)` is the dot product of the coordinates of $`x` and $`y`.
* {forward}`Module.Basis.posDef_toQuadraticMap_toDual`: over a linearly ordered semiring,
  $`\operatorname{toDual}(b)(x, x) > 0` for every $`x \ne 0`.
* {forward}`Module.Basis.toDual_pos`: over an ordered semiring,
  $`\operatorname{toDual}(b)(x, y) > 0` when $`x` and $`y` have nonnegative coordinates and a common
  basis vector in their supports.
* {forward}`Module.Basis.toDual_self_eq_one_iff`: for a basis over $`\mathbb{Z}`,
  $`\operatorname{toDual}(b)(x, x) = 1` exactly when $`x = b(i)` or $`x = -b(i)` for some $`i`.
* {forward}`Module.Basis.lid_rTensor_toDual_sum_tmul_self`,
  {forward}`Module.Basis.forall_lid_rTensor_toDual_eq_iff`: $`\sum_i b(i) \otimes b(i)` is the
  unique element of $`M \otimes M` whose contraction against $`\operatorname{toDual}(b)(f)` is $`f`
  for every $`f`.
* {forward}`Module.Basis.sum_tmul_eq_sum_tmul_self_iff`:
  $`\sum_i u(i) \otimes v(i) = \sum_i b(i) \otimes b(i)` exactly when
  $`\operatorname{toDual}(b)(u(i), v(j)) = \delta_{ij}`.
* {forward}`Module.Basis.dualBases_of_toDual_eq`: if
  $`\operatorname{toDual}(b)(u(i), v(j)) = \delta_{ij}`, then $`v` and the functionals
  $`\operatorname{toDual}(b)(u(i))` are dual bases; in particular $`v` is a basis (and so is $`u`,
  by symmetry).
-/

public section

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (b : Basis ι R M)

/-! ### The weighted bilinear form of a basis -/

/-- *The weighted bilinear form of a basis*: for weights $`w : \iota \to R`, the bilinear form in
which the basis vectors are orthogonal with {lean}`∀ i, b.weightedToDual w (b i) (b i) = w i`
({forward}`Module.Basis.weightedToDual_apply`). It is {lean}`b.toDual` precomposed with the diagonal
map $`b i \mapsto w i \cdot b i`, and the weight $`1` gives {lean}`b.toDual`
({forward}`Module.Basis.weightedToDual_one`). -/
noncomputable def weightedToDual (w : ι → R) : LinearMap.BilinForm R M :=
  b.toDual ∘ₗ b.constr R fun i => w i • b i

/-- *Pairing with a basis vector on the right reads off a weighted coordinate*:
{lean}`b.weightedToDual w x (b j) = w j * b.repr x j`. -/
theorem weightedToDual_apply_left (w : ι → R) (x : M) (j : ι) :
    b.weightedToDual w x (b j) = w j * b.repr x j := by
  have h : LinearMap.flip (b.weightedToDual w) (b j) = w j • b.coord j := by
    refine b.ext fun i => ?_
    rcases eq_or_ne i j with rfl | h
    · simp [weightedToDual, toDual_apply]
    · simp [weightedToDual, toDual_apply, h, h.symm]
  exact LinearMap.congr_fun h x

/-- *The basis vectors are orthogonal for the weighted form*, with $`\langle b i, b i\rangle = w i`.
-/
@[simp]
theorem weightedToDual_apply (w : ι → R) (i j : ι) :
    b.weightedToDual w (b i) (b j) = if i = j then w i else 0 := by
  rw [weightedToDual_apply_left, repr_self, Finsupp.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

/-- *The weight $`1` gives the bilinear form of the basis.* -/
@[simp]
theorem weightedToDual_one : b.weightedToDual (fun _ => 1) = b.toDual :=
  LinearMap.BilinForm.ext_basis b fun i j => by simp [toDual_apply]

/-- *The weighted bilinear form of a basis is symmetric.* -/
theorem weightedToDual_comm (w : ι → R) (x y : M) :
    b.weightedToDual w x y = b.weightedToDual w y x := by
  have h : LinearMap.flip (b.weightedToDual w) = b.weightedToDual w :=
    LinearMap.BilinForm.ext_basis b fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rfl
      · simp [h, h.symm]
  exact LinearMap.congr_fun₂ h y x

/-- *The weighted bilinear form of a basis is a symmetric bilinear form.* -/
theorem isSymm_weightedToDual (w : ι → R) : (b.weightedToDual w).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (b.weightedToDual_comm w)

/-- *The weighted bilinear form of a basis is a weighted dot product of coordinates*:
$`\operatorname{weightedToDual}(b, w)(x, y) = \sum_i w(i) \cdot (x_i \cdot y_i)`, where $`x_i` and
$`y_i` are the coordinates of {lean}`x` and {lean}`y` at $`b(i)`, summed over the support of the
coordinates of {lean}`x`. -/
theorem weightedToDual_apply_eq_finsuppSum (w : ι → R) (x y : M) :
    b.weightedToDual w x y = (b.repr x).sum fun i c => w i * (c * b.repr y i) := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, weightedToDual_comm, weightedToDual_apply_left,
    smul_eq_mul, mul_left_comm]

/-- *The weighted bilinear form of a basis is nondegenerate when the weights are
non-zero-divisors.* -/
theorem nondegenerate_weightedToDual {w : ι → R} (hw : ∀ i, w i ∈ nonZeroDivisors R) :
    (b.weightedToDual w).Nondegenerate := by
  have hL : (b.weightedToDual w).SeparatingLeft := fun x hx =>
    b.ext_elem fun j => by
      simpa [mul_left_mem_nonZeroDivisors_eq_zero_iff (hw j)] using
        (b.weightedToDual_apply_left w x j).symm.trans (hx (b j))
  exact ⟨hL, fun y hy => hL y fun x => (b.weightedToDual_comm w y x).trans (hy x)⟩

/-- *The weighted bilinear form of a basis is positive definite for positive weights*, over a
linearly ordered semiring: {lean}`b.weightedToDual w x x`, the sum of the squares of the coordinates
of {lean}`x` weighted by {lean}`w`, is positive for $`x \ne 0`. -/
theorem posDef_toQuadraticMap_weightedToDual [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] {w : ι → R} (hw : ∀ i, 0 < w i) :
    (LinearMap.BilinMap.toQuadraticMap (b.weightedToDual w)).PosDef := by
  intro x hx
  rw [LinearMap.BilinMap.toQuadraticMap_apply, weightedToDual_apply_eq_finsuppSum]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hx)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (mul_self_nonneg _))
    ⟨i, Finsupp.mem_support_iff.mpr hi, mul_pos (hw i) (mul_self_pos.mpr hi)⟩

/-! ### The bilinear form of a basis -/

/-- *The bilinear form of a basis is symmetric.* -/
theorem toDual_comm (x y : M) : b.toDual x y = b.toDual y x := by
  simpa using b.weightedToDual_comm (fun _ => 1) x y

/-- *The bilinear form of a basis is a symmetric bilinear form.* -/
theorem isSymm_toDual : LinearMap.BilinForm.IsSymm b.toDual :=
  LinearMap.BilinForm.isSymm_def.mpr b.toDual_comm

/-- *The bilinear form of a basis is nondegenerate.* -/
theorem nondegenerate_toDual : LinearMap.BilinForm.Nondegenerate b.toDual := by
  simpa using b.nondegenerate_weightedToDual (w := fun _ => 1) fun _ => one_mem _

/-- *The bilinear form of a basis is the dot product of coordinates*, summed over the support
of the coordinates of {lean}`x`. -/
theorem toDual_apply_eq_finsuppSum (x y : M) :
    b.toDual x y = (b.repr x).sum fun i c => c * b.repr y i := by
  simpa using b.weightedToDual_apply_eq_finsuppSum (fun _ => 1) x y

/-- *The bilinear form of a finite basis is the dot product of coordinates.* -/
theorem toDual_apply_eq_sum [Fintype ι] (x y : M) :
    b.toDual x y = ∑ i, b.repr x i * b.repr y i :=
  (b.toDual_apply_eq_finsuppSum x y).trans (Finsupp.sum_fintype _ _ fun _ => zero_mul _)

/-- *The bilinear form of a basis over a linearly ordered semiring is positive definite*:
{lean}`b.toDual x x`, the sum of the squares of the coordinates of {lean}`x`, is positive for
$`x \ne 0`. -/
theorem posDef_toQuadraticMap_toDual [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] :
    (LinearMap.BilinMap.toQuadraticMap b.toDual).PosDef := by
  simpa using b.posDef_toQuadraticMap_weightedToDual (w := fun _ => 1) fun _ => one_pos

/-- *The bilinear form of a basis is positive on the positive cone*: if {lean}`x` and {lean}`y` have
nonnegative coordinates and share a basis vector in their supports, then {lean}`b.toDual x y > 0`.
-/
theorem toDual_pos [PartialOrder R] [IsStrictOrderedRing R] {x y : M}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) {i : ι} (hxi : 0 < b.repr x i)
    (hyi : 0 < b.repr y i) : 0 < b.toDual x y := by
  rw [toDual_apply_eq_finsuppSum]
  refine lt_of_lt_of_le (mul_pos hxi hyi) ?_
  exact Finset.single_le_sum (f := fun j => b.repr x j * b.repr y j)
    (fun j _ => mul_nonneg (hx j) (hy j)) (Finsupp.mem_support_iff.2 hxi.ne')

/-- A linear equivalence matching two bases up to reindexing transports their orthonormal
bilinear forms. -/
theorem toDual_comp_of_basis {N κ : Type*} [AddCommMonoid N] [Module R N] [DecidableEq κ]
    (b' : Basis κ R N) (e : M ≃ₗ[R] N) (σ : ι ≃ κ) (h : ∀ i, e (b i) = b' (σ i)) :
    LinearMap.BilinForm.comp b'.toDual e.toLinearMap e.toLinearMap = b.toDual := by
  refine LinearMap.BilinForm.ext_basis b fun i j => ?_
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, h, toDual_apply,
    Equiv.apply_eq_iff_eq]

end Module.Basis

/-! ### The tensor dual to the form of a basis -/

namespace Module.Basis

open Matrix TensorProduct

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
  [DecidableEq ι] (b : Basis ι R M)

/-- *Contraction reproduces against $`\sum_i b(i) \otimes b(i)`*: contracting the first factor of
$`\sum_i b(i) \otimes b(i)` against {lean}`b.toDual f` returns {lean}`f`. -/
theorem lid_rTensor_toDual_sum_tmul_self (f : M) :
    TensorProduct.lid R M ((b.toDual f).rTensor M (∑ i, b i ⊗ₜ[R] b i)) = f := by
  simp [toDual_apply_left, b.sum_repr]

/-- *$`\sum_i b(i) \otimes b(i)` is the unique reproducing tensor*: an element {lean}`x` of
$`M \otimes M` whose first factor contracts against $`\operatorname{toDual}(b)(f)` to $`f`, for
every $`f`, is $`\sum_i b(i) \otimes b(i)`. -/
theorem forall_lid_rTensor_toDual_eq_iff (x : M ⊗[R] M) :
    (∀ f, TensorProduct.lid R M ((b.toDual f).rTensor M x) = f) ↔
      x = ∑ i, b i ⊗ₜ[R] b i := by
  refine ⟨fun h => (equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun k => ?_,
    fun h => h ▸ b.lid_rTensor_toDual_sum_tmul_self⟩
  rw [equivFinsuppOfBasisLeft_apply, equivFinsuppOfBasisLeft_apply, ← coe_toDual_self, h,
    lid_rTensor_toDual_sum_tmul_self]

/-- *The Gram matrix of two families for {lean}`b.toDual`* is the product of the transposed
coordinate matrix of the first with the coordinate matrix of the second. -/
theorem transpose_toMatrix_mul_toMatrix (u v : ι → M) :
    (b.toMatrix u)ᵀ * b.toMatrix v = Matrix.of fun i j => b.toDual (u i) (v j) := by
  ext i j
  simp [Matrix.mul_apply, toMatrix_apply, toDual_apply_eq_sum]

/-- *The dual-basis criterion for $`\sum_i b(i) \otimes b(i)`*: for families {lean}`u` and {lean}`v`
indexed by the same finite type as {lean}`b`, $`\sum_i u(i) \otimes v(i) = \sum_i b(i) \otimes b(i)`
exactly when {lean}`u` and {lean}`v` are dual for the form {lean}`b.toDual`, that is
$`\operatorname{toDual}(b)(u(i), v(j)) = \delta_{ij}`. No basis hypothesis is made on {lean}`u` or
{lean}`v`; both are then bases ({forward}`Module.Basis.dualBases_of_toDual_eq`). -/
theorem sum_tmul_eq_sum_tmul_self_iff (u v : ι → M) :
    ∑ i, u i ⊗ₜ[R] v i = ∑ i, b i ⊗ₜ[R] b i ↔
      ∀ i j, b.toDual (u i) (v j) = if i = j then 1 else 0 := by
  -- Read both sides in the coordinates `k ↦ ∑ i, u_{ik} v_i` of the first factor; the left side
  -- becomes the matrix identity `U Vᵀ = 1` and the pairing condition `Uᵀ V = 1`.
  have hcoord : ∑ i, u i ⊗ₜ[R] v i = ∑ i, b i ⊗ₜ[R] b i ↔
      b.toMatrix u * (b.toMatrix v)ᵀ = 1 := by
    rw [← (equivFinsuppOfBasisLeft b).injective.eq_iff, Finsupp.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun k => ?_
    simp only [map_sum, sum_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    rw [← b.repr.injective.eq_iff, Finsupp.ext_iff]
    refine forall_congr' fun l => ?_
    simp [Matrix.mul_apply, toMatrix_apply, Matrix.one_apply, Finsupp.single_apply,
      eq_comm (a := l)]
  rw [hcoord, mul_eq_one_comm, ← Matrix.transpose_inj, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one, transpose_toMatrix_mul_toMatrix,
    ← Matrix.ext_iff]
  simp [Matrix.one_apply]

omit [Fintype ι] in
/-- *Families dual for {lean}`b.toDual` are bases*: if
$`\operatorname{toDual}(b)(u(i), v(j)) = \delta_{ij}`, then {lean}`v` and the coordinate functionals
$`\operatorname{toDual}(b)(u(i))` are dual bases; in particular {lean}`v` is a basis
({name}`Module.DualBases.basis`). Exchanging the roles of {lean}`u` and {lean}`v`
({name}`Module.Basis.toDual_comm`) shows that {lean}`u` is a basis too. -/
theorem dualBases_of_toDual_eq [Finite ι] {u v : ι → M}
    (h : ∀ i j, b.toDual (u i) (v j) = if i = j then 1 else 0) :
    Module.DualBases v fun i => b.toDual (u i) where
  eval_same i := by simp [h]
  eval_of_ne i j hij := by simp [h, hij]
  total {m₁ m₂} hm := by
    have := Fintype.ofFinite ι
    have hsum := (b.sum_tmul_eq_sum_tmul_self_iff u v).mpr h
    have key (m : M) : ∑ i, b.toDual (u i) m • v i = m := by
      simpa [hsum.symm, b.toDual_comm m] using b.lid_rTensor_toDual_sum_tmul_self m
    rw [← key m₁, ← key m₂]
    simp only [hm]

end Module.Basis

/-! ### Vectors of norm one for the form of a basis over $`\mathbb{Z}` -/

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] [DecidableEq ι] (b : Basis ι ℤ M)

/-- *The vectors of norm one for the form of a basis over $`\mathbb{Z}` are the $`\pm b i`.* Over
$`\mathbb{Z}` a nonzero square is at least $`1`, so a sum of squares equal to $`1` has exactly one
nonzero term, and that term is $`1`. The analogue for a basis over $`\mathbb{Q}` fails: for
$`i \ne j`, the vector $`x = (3 b(i) + 4 b(j)) / 5` has {lean}`b.toDual x x = 1`. -/
theorem toDual_self_eq_one_iff (x : M) : b.toDual x x = 1 ↔ ∃ i, x = b i ∨ x = -b i := by
  have hx : b.toDual x x = (b.repr x).sum fun _ c => c ^ 2 := by
    simp [toDual_apply_eq_finsuppSum, Finsupp.sum, sq]
  rw [hx, TauCeti.finsuppSum_sq_eq_one_iff]
  refine exists_congr fun i => or_congr ?_ ?_
  · rw [← b.repr_self, b.repr.injective.eq_iff]
  · rw [← b.repr_self, ← map_neg, b.repr.injective.eq_iff]

end Module.Basis
