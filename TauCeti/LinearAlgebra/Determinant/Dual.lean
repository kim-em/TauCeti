/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines of duals and of dual maps

The top exterior power of the dual of a finite free module $`V` is the dual of its top exterior
power: the pairing
$`(\varphi_1 \land \cdots \land \varphi_n, v_1 \land \cdots \land v_n) \mapsto \det(\varphi_i(v_j))`
identifies $`\det(V^*) \simeq (\det V)^*` ({forward}`TauCeti.detLineDualEquiv`). This is Mathlib's
{name}`exteriorPower.pairingDual` in top degree.

In coordinates, for a basis $`b` of $`V`, the determinant of a family of functionals $`\varphi` in
the dual basis of $`b` times the determinant of a family of vectors $`v` in $`b` is
$`\det(\varphi_i(v_j))` ({forward}`Module.Basis.dualBasis_det_mul_det`); in particular the
determinant of the dual basis of a basis $`u`, in the dual basis of $`b`, is the inverse of the
determinant of $`u` in $`b` ({forward}`Module.Basis.dualBasis_det_dualBasis_mul_det`).

For a linear map $`f : M \to N` of vector spaces, the dual map $`f^* : N^* \to M^*` exchanges kernel
and cokernel up to duality: $`\ker f^* \simeq (\operatorname{coker}(f))^*`
({name}`LinearMap.kerDualMapEquiv`) and $`\operatorname{coker}(f^*) \simeq (\ker f)^*`
({name}`LinearMap.cokerDualMapEquiv`), both from {module}`TauCeti.LinearAlgebra.Dual.Annihilator`.
When kernel and cokernel are finite-dimensional, as for a Fredholm operator, the determinant lines
therefore agree:

$`\det f^* = \det(\ker f^*) \otimes (\det(\operatorname{coker}(f^*)))^* \simeq (\det(\operatorname{coker}(f)))^* \otimes (\det(\ker f))^{**}`
$`\simeq \det(\ker f) \otimes (\det(\operatorname{coker}(f)))^* = \det f`

({forward}`LinearMap.detLineDualMapEquiv`), using the pairing of the first paragraph twice, the
evaluation isomorphism of the line $`\det(\ker f)` with its double dual, and the symmetry of the
tensor product. No bases or complements are chosen. The part of this not involving $`f` is the
identification $`\det(Y^*) \otimes (\det(X^*))^* \simeq \det X \otimes (\det Y)^*` for
finite-dimensional $`X` and $`Y` ({forward}`TauCeti.detLineDualTMulDualEquiv`), which sends
$`a \otimes \langle\cdot, w\rangle` to $`w \otimes \langle a, \cdot\rangle`
({forward}`TauCeti.detLineDualTMulDualEquiv_tmul_dualMap_eval`);
{forward}`LinearMap.detLineDualMapEquiv` is this identification for $`X = \ker f` and
$`Y = \operatorname{coker}(f)`, after transport along $`\ker f^* \simeq (\operatorname{coker}(f))^*`
and $`\operatorname{coker}(f^*) \simeq (\ker f)^*` ({forward}`LinearMap.detLineDualMapEquiv_def`).
Its value on exterior products is {forward}`LinearMap.smul_detLineDualMapEquiv_tmul`. The underlying
dimension count is that the kernel and cokernel of $`f^*` have the dimensions of the cokernel and
kernel of $`f` ({name}`LinearMap.finrank_ker_dualMap_eq_finrank_quotient_range`,
{name}`LinearMap.finrank_quotient_range_dualMap`), so $`f^*` has index minus that of $`f`.

This identifies the determinant line of the algebraic dual map $`f^*`, on full algebraic duals
over a field, with that of $`f`.

A map $`g` whose kernel and cokernel are copies of the cokernel and kernel of $`f` themselves,
rather than of their duals, has instead the dual determinant line: identifications
$`e_1 : \ker g \simeq \operatorname{coker}(f)` and $`e_2 : \operatorname{coker}(g) \simeq \ker f`
give

$`\det g = \det(\ker g) \otimes (\det(\operatorname{coker}(g)))^* \simeq \det(\operatorname{coker}(f)) \otimes (\det(\ker f))^* \simeq (\det f)^*`

({forward}`LinearMap.detLineEquivDualOfKerCoker`), under which $`x \otimes \psi` pairs with
$`u \otimes \varphi` to $`\varphi(e_1(x)) \cdot \psi(e_2^{-1}(u))`. The pairing is symmetric in $`f`
and $`g`, and for bijective maps it is the pairing of $`K` with itself. The Hilbert space adjoint of
a Fredholm operator is the case in point: its kernel is the orthogonal complement of the range, a
copy of the cokernel
({name (scope := "TauCeti.Analysis.Fredholm.DeterminantLine.Basic")}`ContinuousLinearMap.detLineAdjointEquivDual`).

## Main declarations

* {forward}`Module.Basis.dualBasis_det_mul_det`:
  $`\det_{b^*} \varphi \cdot \det_b v = \det(\varphi_i(v_j))`.
* {forward}`Module.Basis.dualBasis_det_dualBasis_mul_det`: $`\det_{b^*} u^* \cdot \det_b u = 1`.
* {forward}`TauCeti.detLineDualEquiv`: the isomorphism $`\det(V^*) \simeq (\det V)^*`, with value
  {forward}`TauCeti.detLineDualEquiv_ιMulti_ιMulti`, also on families of any length
  ({forward}`TauCeti.detLineDualEquiv_apply_of_coe_eq_ιMulti`); the exterior product of a dual basis
  pairs with that of the basis to $`1`
  ({forward}`TauCeti.detLineDualEquiv_apply_of_coe_eq_dualBasis`), and to $`(-1)^{p \cdot q}` with
  its two blocks exchanged ({forward}`TauCeti.detLineDualEquiv_apply_of_coe_eq_dualBasis_append`).
* {forward}`LinearMap.detLineDualMapEquiv`: the isomorphism $`\det f^* \simeq \det f`, with value
  {forward}`LinearMap.smul_detLineDualMapEquiv_tmul`.
* {forward}`TauCeti.detLineDualTMulDualEquiv`: the isomorphism
  $`\det(Y^*) \otimes (\det(X^*))^* \simeq \det X \otimes (\det Y)^*`, with value
  {forward}`TauCeti.detLineDualTMulDualEquiv_tmul_dualMap_eval`;
  {forward}`LinearMap.detLineDualMapEquiv` is defined through it
  ({forward}`LinearMap.detLineDualMapEquiv_def`).
* {forward}`LinearMap.detLineEquivDualOfKerCoker`: the isomorphism $`\det g \simeq (\det f)^*` for
  $`\ker g \simeq \operatorname{coker}(f)` and $`\operatorname{coker}(g) \simeq \ker f`, with value
  {forward}`LinearMap.detLineEquivDualOfKerCoker_tmul_tmul`, symmetry
  {forward}`LinearMap.detLineEquivDualOfKerCoker_symm_symm_apply` and bijective case
  {forward}`LinearMap.detLineEquivDualOfKerCoker_apply_detLineEquivOfBijective_symm_one`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. *118* (2016), 203–268, arXiv:1304.6368 (dualization of
  determinant lines).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- The *determinant line of the dual* of a finite free module is the dual of its determinant line:
$`\varphi_1 \land \cdots \land \varphi_n` acts on $`v_1 \land \cdots \land v_n` by
$`\det(\varphi_i(v_j))` ({forward}`TauCeti.detLineDualEquiv_ιMulti_ιMulti`). This is
{name}`exteriorPower.pairingDual` in top degree. -/
def detLineDualEquiv : detLine R (Dual R V) ≃ₗ[R] Dual R (detLine R V) :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· (Dual R V)) (Module.dual_finrank_eq R V))).trans
    (LinearEquiv.ofBijective _ (exteriorPower.bijective_pairingDual R V _))

variable {R V}

@[simp]
theorem detLineDualEquiv_ιMulti_ιMulti (φ : Fin (finrank R (Dual R V)) → Dual R V)
    (v : Fin (finrank R V) → V) :
    detLineDualEquiv R V (exteriorPower.ιMulti R _ φ) (exteriorPower.ιMulti R _ v) =
      (Matrix.of fun i j ↦ φ (Fin.cast (Module.dual_finrank_eq R V).symm j) (v i)).det := by
  simp only [detLineDualEquiv, LinearEquiv.trans_apply,
    exteriorPower.ofEq_ιMulti (Module.dual_finrank_eq R V), LinearEquiv.ofBijective_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]

/-- *The pairing $`\det(V^*) \simeq (\det V)^*` on exterior products of any length.* If {lean}`x`
and {lean}`y` are the exterior products of families {lean}`φ` of functionals and {lean}`v` of
vectors, of lengths {lean}`n` and $`m = \dim V`, then {lean}`x` pairs with {lean}`y` to
$`\det(\varphi_j(v_i))`. Unlike {name}`detLineDualEquiv_ιMulti_ιMulti`, the elements are given by
their values in the exterior algebra, so the lengths of the families are only propositionally equal
to the dimension. -/
theorem detLineDualEquiv_apply_of_coe_eq_ιMulti {n m : ℕ} (hm : finrank R V = m) (h : m = n)
    {x : detLine R (Dual R V)} {y : detLine R V} {φ : Fin n → Dual R V} {v : Fin m → V}
    (hx : (x : ExteriorAlgebra R (Dual R V)) = ExteriorAlgebra.ιMulti R n φ)
    (hy : (y : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R m v) :
    detLineDualEquiv R V x y = (Matrix.of fun i j ↦ φ (Fin.cast h j) (v i)).det := by
  subst h hm
  have hx' : x = exteriorPower.ιMulti R _ (φ ∘ Fin.cast (Module.dual_finrank_eq R V)) :=
    Subtype.ext (by rw [hx, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_comp_cast])
  have hy' : y = exteriorPower.ιMulti R _ v :=
    Subtype.ext (by rw [hy, exteriorPower.ιMulti_apply_coe])
  rw [hx', hy', detLineDualEquiv_ιMulti_ιMulti]
  simp

/-- *The pairing of dual bases.* The exterior product of the dual basis of a basis {lean}`c` of
{lean}`V` pairs with the exterior product of {lean}`c` to $`1`. -/
theorem detLineDualEquiv_apply_of_coe_eq_dualBasis [Nontrivial R] {n : ℕ}
    (c : Basis (Fin n) R V) {x : detLine R (Dual R V)} {y : detLine R V}
    (hx : (x : ExteriorAlgebra R (Dual R V)) = ExteriorAlgebra.ιMulti R n c.dualBasis)
    (hy : (y : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n c) :
    detLineDualEquiv R V x y = 1 := by
  rw [detLineDualEquiv_apply_of_coe_eq_ιMulti (finrank_eq_card_basis c |>.trans
    (Fintype.card_fin n)) rfl hx hy]
  convert Matrix.det_one (R := R) (n := Fin n)
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- *The pairing of dual bases, with the blocks exchanged.* For a basis {lean}`c` of {lean}`V`
indexed by {lean}`Fin (p + q)`, the exterior product of its dual basis with the two blocks
exchanged, the last {lean}`q` functionals first, pairs with the exterior product of {lean}`c` to
$`(-1)^{p \cdot q}`. The blocks may be renumbered along {name}`Fin.cast`. -/
theorem detLineDualEquiv_apply_of_coe_eq_dualBasis_append [Nontrivial R] {p q n₁ n₂ : ℕ}
    (c : Basis (Fin (p + q)) R V) (h₁ : n₁ = q) (h₂ : n₂ = p)
    {x : detLine R (Dual R V)} {y : detLine R V}
    (hx : (x : ExteriorAlgebra R (Dual R V)) = ExteriorAlgebra.ιMulti R (n₁ + n₂)
      (Fin.append ((c.dualBasis ∘ Fin.natAdd p) ∘ Fin.cast h₁)
        ((c.dualBasis ∘ Fin.castAdd q) ∘ Fin.cast h₂)))
    (hy : (y : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R (p + q) c) :
    detLineDualEquiv R V x y = (-1) ^ (p * q) := by
  obtain ⟨x₀, hx₀⟩ := exists_detLine_coe_eq_ιMulti (V := Dual R V)
    (by rw [Module.dual_finrank_eq, finrank_eq_card_basis c, Fintype.card_fin]) c.dualBasis
  have hx' : x = (-1 : R) ^ (p * q) • x₀ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, hx, hx₀, ExteriorAlgebra.ιMulti_append_comp_cast,
      ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 2
    exact (Fin.append_castAdd_natAdd (f := c.dualBasis))
  rw [hx', map_smul, LinearMap.smul_apply, detLineDualEquiv_apply_of_coe_eq_dualBasis c hx₀ hy,
    smul_eq_mul, mul_one]

section DualTMul

variable (K : Type*) [Field K] (X Y : Type*) [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]

/-- *Determinant lines of a pair of duals.* The identification
$`\det(Y^*) \otimes (\det(X^*))^* \simeq \det X \otimes (\det Y)^*` given by the pairings
$`\det(V^*) \simeq (\det V)^*` ({name}`TauCeti.detLineDualEquiv`) on both factors, the evaluation
isomorphism of $`\det X` with its double dual, and the symmetry of the tensor product. For a linear
map $`f` with kernel {lean}`X` and cokernel {lean}`Y`, the dual map $`f^*` has kernel $`Y^*` and
cokernel $`X^*`, and the determinant line of $`f^*` is identified with that of $`f` through this
({forward}`LinearMap.detLineDualMapEquiv`). It sends $`a \otimes b` to $`x \otimes \psi`, with
$`\psi` the functional paired with $`a` and $`x` the vector whose pairing with each
$`\xi \in \det(X^*)` is $`b \xi` ({forward}`TauCeti.detLineDualTMulDualEquiv_tmul_dualMap_eval`). -/
def detLineDualTMulDualEquiv :
    detLine K (Dual K Y) ⊗[K] Dual K (detLine K (Dual K X)) ≃ₗ[K]
      detLine K X ⊗[K] Dual K (detLine K Y) :=
  TensorProduct.congr (detLineDualEquiv K Y)
      ((detLineDualEquiv K X).symm.dualMap ≪≫ₗ (evalEquiv K (detLine K X)).symm) ≪≫ₗ
    TensorProduct.comm K _ _

variable {K X Y}

/-- {name}`TauCeti.detLineDualTMulDualEquiv` on a pure tensor $`a \otimes b`: the second factor of
the image is the functional paired with {lean}`a`, and the first is read off from {lean}`b` through
the pairing of $`\det X` with $`\det(X^*)` and evaluation. -/
theorem detLineDualTMulDualEquiv_tmul (a : detLine K (Dual K Y))
    (b : Dual K (detLine K (Dual K X))) :
    detLineDualTMulDualEquiv K X Y (a ⊗ₜ b) =
      (evalEquiv K (detLine K X)).symm ((detLineDualEquiv K X).symm.dualMap b) ⊗ₜ
        detLineDualEquiv K Y a := by
  rw [detLineDualTMulDualEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.comm_tmul, LinearEquiv.trans_apply]

/-- *The value of {name}`TauCeti.detLineDualTMulDualEquiv`.* For $`w \in \det X`, the functional on
$`\det(X^*)` pairing each element with {lean}`w` is sent back to {lean}`w`:
$`a \otimes (\xi \mapsto \langle\xi, w\rangle)` goes to $`w \otimes \langle a, \cdot\rangle`. Every
functional on the line $`\det(X^*)` is of this form. -/
@[simp]
theorem detLineDualTMulDualEquiv_tmul_dualMap_eval (a : detLine K (Dual K Y))
    (w : detLine K X) :
    detLineDualTMulDualEquiv K X Y (a ⊗ₜ (detLineDualEquiv K X).dualMap (Dual.eval K _ w)) =
      w ⊗ₜ detLineDualEquiv K Y a := by
  rw [detLineDualTMulDualEquiv_tmul, ← LinearEquiv.dualMap_symm, LinearEquiv.symm_apply_apply,
    ← evalEquiv_apply, LinearEquiv.symm_apply_apply]

end DualTMul

end TauCeti

namespace Module.Basis

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The determinant of a family {lean}`v` of functionals in the dual basis of {lean}`b`, times the
determinant of a family {lean}`u` of vectors in {lean}`b`, is the determinant of the matrix of
values $`v_i(u_j)`. -/
theorem dualBasis_det_mul_det (b : Basis ι R M) (v : ι → Dual R M) (u : ι → M) :
    b.dualBasis.det v * b.det u = (Matrix.of fun i j ↦ v i (u j)).det := by
  rw [det_apply, det_apply, ← Matrix.det_transpose, ← Matrix.det_mul]
  congr 1
  ext i j
  conv_rhs => rw [Matrix.of_apply, ← b.sum_repr (u j), map_sum]
  simp [Matrix.mul_apply, toMatrix_apply, mul_comm]

/-- The determinant of the dual basis of {lean}`u` in the dual basis of {lean}`b` is the inverse of
the determinant of {lean}`u` in {lean}`b`: their product is $`1`. -/
theorem dualBasis_det_dualBasis_mul_det (b u : Basis ι R M) :
    b.dualBasis.det u.dualBasis * b.det u = 1 := by
  rw [dualBasis_det_mul_det]
  convert Matrix.det_one (R := R) (n := ι)
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply]

end Module.Basis

namespace LinearMap

open TauCeti

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)

/-- The isomorphism $`\det(\ker f^*) \simeq (\det(\operatorname{coker}(f)))^*` underlying
{forward}`detLineDualMapEquiv`: the kernel factor of $`\det f^*` is the dual of the cokernel factor
of $`\det f`. -/
def detLineKerDualMapEquiv [FiniteDimensional K (N ⧸ range f)] :
    TauCeti.detLine K (ker f.dualMap) ≃ₗ[K] Dual K (TauCeti.detLine K (N ⧸ range f)) :=
  (LinearEquiv.detLineCongr f.kerDualMapEquiv).trans (detLineDualEquiv K (N ⧸ range f))

/-- {name}`LinearMap.detLineKerDualMapEquiv` transports along
$`\ker f^* \simeq (\operatorname{coker}(f))^*` and then pairs $`\det((\operatorname{coker}(f))^*)`
with $`\det(\operatorname{coker}(f))`. -/
theorem detLineKerDualMapEquiv_apply [FiniteDimensional K (N ⧸ range f)]
    (a : TauCeti.detLine K (ker f.dualMap)) :
    f.detLineKerDualMapEquiv a =
      detLineDualEquiv K (N ⧸ range f) (LinearEquiv.detLineCongr f.kerDualMapEquiv a) :=
  (rfl)

/-- The isomorphism $`\det(\operatorname{coker}(f^*)) \simeq (\det(\ker f))^*` underlying
{forward}`detLineDualMapEquiv`: the cokernel factor of $`\det f^*` is the dual of the kernel factor
of $`\det f`. -/
def detLineCokerDualMapEquiv [FiniteDimensional K (ker f)] :
    TauCeti.detLine K (Dual K M ⧸ range f.dualMap) ≃ₗ[K] Dual K (TauCeti.detLine K (ker f)) :=
  (LinearEquiv.detLineCongr f.cokerDualMapEquiv).trans (detLineDualEquiv K (ker f))

/-- {name}`LinearMap.detLineCokerDualMapEquiv` transports along
$`\operatorname{coker}(f^*) \simeq (\ker f)^*` and then pairs $`\det((\ker f)^*)` with
$`\det(\ker f)`. -/
theorem detLineCokerDualMapEquiv_apply [FiniteDimensional K (ker f)]
    (z : TauCeti.detLine K (Dual K M ⧸ range f.dualMap)) :
    f.detLineCokerDualMapEquiv z =
      detLineDualEquiv K (ker f) (LinearEquiv.detLineCongr f.cokerDualMapEquiv z) :=
  (rfl)

/-- The *determinant line of the dual map* is the determinant line of the map:
$`\det f^* = \det(\ker f^*) \otimes (\det(\operatorname{coker}(f^*)))^*` is identified with
$`\det f = \det(\ker f) \otimes (\det(\operatorname{coker}(f)))^*` through
$`\ker f^* \simeq (\operatorname{coker}(f))^*`, $`\operatorname{coker}(f^*) \simeq (\ker f)^*`,
followed by {name}`TauCeti.detLineDualTMulDualEquiv`: the pairing $`\det(W^*) \simeq (\det W)^*` on
both factors, the evaluation isomorphism of $`\det(\ker f)` with its double dual, and the symmetry
of the tensor product. Its value on exterior products is
{forward}`LinearMap.smul_detLineDualMapEquiv_tmul`. -/
def detLineDualMapEquiv [FiniteDimensional K (ker f)] [FiniteDimensional K (N ⧸ range f)] :
    f.dualMap.detLine ≃ₗ[K] f.detLine :=
  TensorProduct.congr f.kerDualMapEquiv.detLineCongr
      f.cokerDualMapEquiv.detLineCongr.symm.dualMap ≪≫ₗ
    detLineDualTMulDualEquiv K (ker f) (N ⧸ range f)

/-- {name}`LinearMap.detLineDualMapEquiv` is {name}`TauCeti.detLineDualTMulDualEquiv` for the kernel
and the cokernel of {lean}`f`, after transport along $`\ker f^* \simeq (\operatorname{coker}(f))^*`
and $`\operatorname{coker}(f^*) \simeq (\ker f)^*`. -/
theorem detLineDualMapEquiv_def [FiniteDimensional K (ker f)]
    [FiniteDimensional K (N ⧸ range f)] :
    f.detLineDualMapEquiv = TensorProduct.congr f.kerDualMapEquiv.detLineCongr
        f.cokerDualMapEquiv.detLineCongr.symm.dualMap ≪≫ₗ
      detLineDualTMulDualEquiv K (ker f) (N ⧸ range f) :=
  (rfl)

/-- {name}`detLineDualMapEquiv` on a pure tensor, in terms of its two factors: the kernel factor of
$`\det f^*` becomes the cokernel factor of $`\det f` through
{name}`LinearMap.detLineKerDualMapEquiv`, and the cokernel factor of $`\det f^*` the kernel factor
of $`\det f` through the dual of {name}`LinearMap.detLineCokerDualMapEquiv` and evaluation. -/
theorem detLineDualMapEquiv_tmul [FiniteDimensional K (ker f)]
    [FiniteDimensional K (N ⧸ range f)] (a : TauCeti.detLine K (ker f.dualMap))
    (β : Dual K (TauCeti.detLine K (Dual K M ⧸ range f.dualMap))) :
    f.detLineDualMapEquiv (a ⊗ₜ β) =
      (evalEquiv K _).symm (f.detLineCokerDualMapEquiv.symm.dualMap β) ⊗ₜ
        f.detLineKerDualMapEquiv a := by
  simp [detLineDualMapEquiv_def, detLineDualTMulDualEquiv_tmul, detLineKerDualMapEquiv_apply,
    detLineCokerDualMapEquiv, ← LinearEquiv.dualMap_trans]

variable {f}

/-- The kernel factor of {name}`detLineDualMapEquiv`: the image of
$`\varphi_1 \land \cdots \land \varphi_c`, for functionals $`\varphi_i` on {lean}`N` vanishing on
{lean}`range f`, is the functional on $`\det(\operatorname{coker}(f))` sending the exterior product
of the classes of $`n_1, \ldots, n_c` to $`\det(\varphi_j(n_i))`. -/
private theorem detLineKerDualMapEquiv_ιMulti [FiniteDimensional K (N ⧸ range f)]
    (φ : Fin (finrank K (ker f.dualMap)) → ker f.dualMap)
    (n : Fin (finrank K (N ⧸ range f)) → N) :
    f.detLineKerDualMapEquiv (exteriorPower.ιMulti K _ φ)
        (exteriorPower.ιMulti K _ ((range f).mkQ ∘ n)) =
      (Matrix.of fun i j ↦
        (φ (Fin.cast f.finrank_ker_dualMap_eq_finrank_quotient_range.symm j) : Dual K N)
          (n i)).det := by
  simp only [detLineKerDualMapEquiv, LinearEquiv.trans_apply, LinearEquiv.detLineCongr_ιMulti,
    detLineDualEquiv_ιMulti_ιMulti, Function.comp_apply, Submodule.mkQ_apply,
    kerDualMapEquiv_apply_mk, Fin.cast_cast]

/-- The cokernel factor of {name}`detLineDualMapEquiv`: the image of the exterior product of the
classes of functionals $`\theta_1, \ldots, \theta_k` on {lean}`M` is the functional on
$`\det(\ker f)` sending $`u_1 \land \cdots \land u_k` to $`\det(\theta_j(u_i))`. -/
private theorem detLineCokerDualMapEquiv_ιMulti [FiniteDimensional K (ker f)]
    (θ : Fin (finrank K (Dual K M ⧸ range f.dualMap)) → Dual K M)
    (u : Fin (finrank K (ker f)) → ker f) :
    f.detLineCokerDualMapEquiv (exteriorPower.ιMulti K _ ((range f.dualMap).mkQ ∘ θ))
        (exteriorPower.ιMulti K _ u) =
      (Matrix.of fun i j ↦ θ (Fin.cast f.finrank_quotient_range_dualMap.symm j) (u i)).det := by
  simp only [detLineCokerDualMapEquiv, LinearEquiv.trans_apply, LinearEquiv.detLineCongr_ιMulti,
    detLineDualEquiv_ιMulti_ιMulti, Function.comp_apply, Submodule.mkQ_apply,
    cokerDualMapEquiv_mk_apply, Fin.cast_cast]

/-- *The value of {name}`detLineDualMapEquiv` on exterior products.* Let
$`\varphi_1, \ldots, \varphi_c` be functionals on {lean}`N` vanishing on {lean}`range f` and
{lean}`β` a functional on $`\det(\operatorname{coker}(f^*))`. The image of
$`(\varphi_1 \land \cdots \land \varphi_c) \otimes \beta` is $`x \otimes \psi`, where {lean}`ψ` is
the functional on $`\det(\operatorname{coker}(f))` sending the exterior product of the classes of
$`n_1, \ldots, n_c` to $`\det(\varphi_j(n_i))`, and $`x \in \det(\ker f)` is determined by pairing
with the classes of functionals $`\theta_1, \ldots, \theta_k` on {lean}`M`: for every
$`u_1, \ldots, u_k` in {lean}`ker f`,
$`\det(\theta_j(u_i)) \cdot x = \beta(\theta_1 \land \cdots \land \theta_k) \cdot (u_1 \land \cdots \land u_k)`.
-/
theorem smul_detLineDualMapEquiv_tmul [FiniteDimensional K (ker f)]
    [FiniteDimensional K (N ⧸ range f)]
    (φ : Fin (finrank K (ker f.dualMap)) → ker f.dualMap)
    (β : Dual K (TauCeti.detLine K (Dual K M ⧸ range f.dualMap)))
    (θ : Fin (finrank K (Dual K M ⧸ range f.dualMap)) → Dual K M)
    (u : Fin (finrank K (ker f)) → ker f) (ψ : Dual K (TauCeti.detLine K (N ⧸ range f)))
    (hψ : ∀ n : Fin (finrank K (N ⧸ range f)) → N,
      ψ (exteriorPower.ιMulti K _ ((range f).mkQ ∘ n)) =
        (Matrix.of fun i j ↦
          (φ (Fin.cast f.finrank_ker_dualMap_eq_finrank_quotient_range.symm j) : Dual K N)
            (n i)).det) :
    (Matrix.of fun i j ↦ θ (Fin.cast f.finrank_quotient_range_dualMap.symm j) (u i)).det •
        f.detLineDualMapEquiv (exteriorPower.ιMulti K _ φ ⊗ₜ β) =
      β (exteriorPower.ιMulti K _ ((range f.dualMap).mkQ ∘ θ)) •
        (exteriorPower.ιMulti K _ u ⊗ₜ ψ) := by
  -- The kernel factor is `ψ`: both functionals agree on the exterior products spanning
  -- `det (coker f)`, since every family of classes lifts to `N`.
  have hker : f.detLineKerDualMapEquiv (exteriorPower.ιMulti K _ φ) = ψ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    obtain ⟨n, rfl⟩ := (range f).mkQ_surjective.comp_left w
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      detLineKerDualMapEquiv_ιMulti, hψ]
  -- The cokernel factor `x` pairs with each functional `ψ'` on `det (ker f)` through `β`, and
  -- `det (ker f)` is a line, so `det (θⱼ uᵢ) • x = β (θ₁ ∧ ⋯ ∧ θ_k) • (u₁ ∧ ⋯ ∧ u_k)`.
  have hcoker := Dual.smul_evalEquiv_symm_dualMap (TauCeti.finrank_detLine K (ker f))
    f.detLineCokerDualMapEquiv β (exteriorPower.ιMulti K _ ((range f.dualMap).mkQ ∘ θ))
    (exteriorPower.ιMulti K _ u)
  rw [← detLineCokerDualMapEquiv_ιMulti, detLineDualMapEquiv_tmul, hker,
    TensorProduct.smul_tmul', hcoker, ← TensorProduct.smul_tmul']

section KerCoker

variable {K : Type*} [Field K] {M N P Q : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  {f : M →ₗ[K] N} {g : P →ₗ[K] Q} [FiniteDimensional K (ker f)]
  [FiniteDimensional K (N ⧸ range f)]

/-- *Determinant lines of maps exchanging kernel and cokernel.* If the kernel of {lean}`g` is
identified with the cokernel of {lean}`f` ({lean}`e₁`) and the cokernel of {lean}`g` with the kernel
of {lean}`f` ({lean}`e₂`), the determinant line
$`\det g = \det(\ker g) \otimes (\det(\operatorname{coker}(g)))^*` is identified with the dual of
$`\det f = \det(\ker f) \otimes (\det(\operatorname{coker}(f)))^*`: $`x \otimes \psi` pairs with
$`u \otimes \varphi` to $`\varphi(e_1(x)) \cdot \psi(e_2^{-1}(u))`, with {lean}`e₁` and $`e_2^{-1}`
acting on determinant lines ({forward}`LinearMap.detLineEquivDualOfKerCoker_tmul_tmul`). For the
Hilbert space adjoint $`g = f^\dagger` of a Fredholm operator, whose kernel is the orthogonal
complement of the range of {lean}`f`, this is the comparison $`\det f^\dagger \simeq (\det f)^*`
({name (scope := "TauCeti.Analysis.Fredholm.DeterminantLine.Basic")}`ContinuousLinearMap.detLineAdjointEquivDual`).
-/
def detLineEquivDualOfKerCoker (e₁ : ker g ≃ₗ[K] N ⧸ range f) (e₂ : (Q ⧸ range g) ≃ₗ[K] ker f) :
    g.detLine ≃ₗ[K] Dual K f.detLine :=
  TensorProduct.congr (LinearEquiv.detLineCongr e₁) (LinearEquiv.detLineCongr e₂).symm.dualMap ≪≫ₗ
    TensorProduct.dualFlipEquiv K _ _

/-- {name}`LinearMap.detLineEquivDualOfKerCoker` pairs $`x \otimes \psi` with $`u \otimes \varphi`
to $`\varphi(e_1(x)) \cdot \psi(e_2^{-1}(u))`. -/
@[simp]
theorem detLineEquivDualOfKerCoker_tmul_tmul (e₁ : ker g ≃ₗ[K] N ⧸ range f)
    (e₂ : (Q ⧸ range g) ≃ₗ[K] ker f) (x : TauCeti.detLine K (ker g))
    (ψ : Dual K (TauCeti.detLine K (Q ⧸ range g))) (u : TauCeti.detLine K (ker f))
    (φ : Dual K (TauCeti.detLine K (N ⧸ range f))) :
    detLineEquivDualOfKerCoker e₁ e₂ (x ⊗ₜ ψ) (u ⊗ₜ φ) =
      φ (LinearEquiv.detLineCongr e₁ x) * ψ (LinearEquiv.detLineCongr e₂.symm u) := by
  rw [mul_comm]
  simp [detLineEquivDualOfKerCoker]

/-- *The pairing is symmetric.* Exchanging the roles of {lean}`f` and {lean}`g`, with the inverse
identifications, pairs $`\det f` with $`\det g` by the same values. -/
theorem detLineEquivDualOfKerCoker_symm_symm_apply [FiniteDimensional K (ker g)]
    [FiniteDimensional K (Q ⧸ range g)] (e₁ : ker g ≃ₗ[K] N ⧸ range f)
    (e₂ : (Q ⧸ range g) ≃ₗ[K] ker f) (a : g.detLine) (b : f.detLine) :
    detLineEquivDualOfKerCoker e₂.symm e₁.symm b a = detLineEquivDualOfKerCoker e₁ e₂ a b := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => rw [map_add, map_add, LinearMap.add_apply, ha, ha']
  | tmul x ψ =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => rw [map_add, LinearMap.add_apply, map_add, hb, hb']
    | tmul u φ =>
      rw [detLineEquivDualOfKerCoker_tmul_tmul, detLineEquivDualOfKerCoker_tmul_tmul,
        LinearEquiv.symm_symm, mul_comm]

/-- *The bijective case.* When {lean}`f` and {lean}`g` are bijective, their determinant lines are
identified with {lean}`K` ({name}`LinearMap.detLineEquivOfBijective`), and through these
identifications {name}`LinearMap.detLineEquivDualOfKerCoker` is the identification of {lean}`K` with
its dual: it pairs the generators $`1` of both lines to $`1`. -/
theorem detLineEquivDualOfKerCoker_apply_detLineEquivOfBijective_symm_one
    (e₁ : ker g ≃ₗ[K] N ⧸ range f) (e₂ : (Q ⧸ range g) ≃ₗ[K] ker f) (hf : Function.Bijective f)
    (hg : Function.Bijective g) (a : g.detLine) :
    detLineEquivDualOfKerCoker e₁ e₂ a ((detLineEquivOfBijective hf).symm 1) =
      detLineEquivOfBijective hg a := by
  -- Both sides are linear in `a`, and `g.detLine` is spanned by `(detLineEquivOfBijective hg)⁻¹ 1`,
  -- the tensor of the empty exterior product of the kernel with a functional taking the value `1`
  -- on the empty exterior product of the cokernel; the same holds for `f`.
  obtain ⟨c, rfl⟩ : ∃ c : K, c • (detLineEquivOfBijective hg).symm 1 = a :=
    ⟨detLineEquivOfBijective hg a, by rw [← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]⟩
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearEquiv.apply_symm_apply,
    detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hg,
    detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hf,
    detLineEquivDualOfKerCoker_tmul_tmul]
  simp [TauCeti.detLineEquivOfFinrankEqZero_ιMulti]

end KerCoker

end LinearMap

