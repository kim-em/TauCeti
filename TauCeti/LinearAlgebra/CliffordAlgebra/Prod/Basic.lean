/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded tensor product of Clifford modules

Let $`Q_1` and $`Q_2` be quadratic forms on $`M_1` and $`M_2`, and let $`E` and $`F` be modules over
their Clifford algebras, given by algebra maps $`\rho_1` and $`\rho_2`; write
$`c_1(v) = \rho_1(\iota(Q_1, v))` and $`c_2(w) = \rho_2(\iota(Q_2, w))`. Suppose $`E` carries a
grading operator $`\gamma`: an involution, $`\gamma^2 = 1`, that anticommutes with every $`c_1(v)`.
Then

  $`c(v, w) = c_1(v) \otimes 1 + \gamma \otimes c_2(w)`

satisfies the Clifford relation $`c(v, w)^2 = Q_1 v + Q_2 w` of the orthogonal sum
$`\operatorname{prod}(Q_1, Q_2)`, so it makes $`E \otimes F` a module over
$`\operatorname{CliffordAlgebra}(\operatorname{prod}(Q_1, Q_2))`
({forward}`AlgHom.cliffordProdTensor`). The cross terms $`c_1(v) \gamma + \gamma c_1(v)` vanish by
anticommutation; this is the Koszul sign of the graded tensor product. Without it, the untwisted
formula $`c_1(v) \otimes 1 + 1 \otimes c_2(w)` generally fails the Clifford relation, because its
cross terms $`2 c_1(v) \otimes c_2(w)` need not vanish.

The first summand acts through the first factor alone: an element $`a` of
$`\operatorname{CliffordAlgebra}(Q_1)`, included by {name}`CliffordAlgebra.map` along
{name}`QuadraticMap.Isometry.inl`, acts by $`\rho_1 a \otimes 1`. A product of $`k` vectors of the
second summand acts by $`\gamma^k \otimes \rho_2 (\cdot)`. If $`F` is graded as well, by
$`\gamma_2`, then the tensor grading $`\gamma \otimes \gamma_2` is again an involution anticommuting
with every $`c(v, w)`, so $`E \otimes F` is a graded module and the construction can be iterated.

Mathlib's {name}`CliffordAlgebra.prodEquiv` identifies
$`\operatorname{CliffordAlgebra}(\operatorname{prod}(Q_1, Q_2))` with the graded tensor product
$`\operatorname{evenOdd}(Q_1) \mathbin{\hat{\otimes}} \operatorname{evenOdd}(Q_2)`, and this action
is the Koszul-signed tensor action through it: an element $`b` of
$`\operatorname{CliffordAlgebra}(Q_2)` of parity $`j` acts by $`\gamma^j \otimes \rho_2 b`, so the
pure tensor $`a \mathbin{\hat{\otimes}} b` acts by $`\rho_1 a \gamma^j \otimes \rho_2 b`, and on a
homogeneous vector $`e` of $`\gamma`-degree $`i` evaluates $`e \otimes f` to
$`(-1)^{i \cdot j} \cdot (\rho_1 a e \otimes \rho_2 b f)`.

For the spinor modules of oriented even-dimensional Euclidean spaces, $`\gamma` is the chirality
operator, and the normalized volume element of $`V \oplus W` then acts by the tensor grading; see
{module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Prod.Orientation`.

## Main definitions

* {forward}`CliffordAlgebra.prodTensorLinearEquiv`:
  $`\operatorname{CliffordAlgebra}(\operatorname{prod}(Q_1, Q_2))` linearly identified with
  $`\operatorname{CliffordAlgebra}(Q_1) \otimes \operatorname{CliffordAlgebra}(Q_2)`.
* {forward}`AlgHom.cliffordProdTensor`: the action of
  $`\operatorname{CliffordAlgebra}(\operatorname{prod}(Q_1, Q_2))` on $`E \otimes F`.

## Main results

* {forward}`CliffordAlgebra.toProd_tmul`: the inverse map of {name}`CliffordAlgebra.prodEquiv` sends
  $`x \mathbin{\hat{\otimes}} y` to the product of the images of $`x` and $`y` under the two summand
  inclusions.
* {forward}`CliffordAlgebra.prodTensorLinearEquiv_symm_tmul`,
  {forward}`CliffordAlgebra.prodTensorLinearEquiv_toProd_tmul`, and
  {forward}`CliffordAlgebra.prodTensorLinearEquiv_map_inl_mul_map_inr`: pure-tensor evaluation of
  {forward (full := CliffordAlgebra.prodTensorLinearEquiv)}`prodTensorLinearEquiv` and its inverse.
* {forward}`AlgHom.cliffordProdTensor_congr`: congruence in the representations and grading
  operator.
* {forward}`AlgHom.cliffordProdTensor_ι`: a vector $`(v, w)` acts by
  $`c_1(v) \otimes 1 + \gamma \otimes c_2(w)`.
* {forward}`AlgHom.cliffordProdTensor_map_inl`: $`\operatorname{CliffordAlgebra}(Q_1)` acts through
  the first factor.
* {forward}`AlgHom.cliffordProdTensor_map_inr_prod`: a product of $`k` vectors of $`M_2` acts by
  $`\gamma^k \otimes \rho_2 (\cdot)`.
* {forward}`AlgHom.cliffordProdTensor_map_inr_of_mem_evenOdd`: an element of
  $`\operatorname{CliffordAlgebra}(Q_2)` of parity $`j` acts by $`\gamma^j \otimes \rho_2 (\cdot)`.
* {forward}`AlgHom.cliffordProdTensor_toProd_tmul` and
  {forward}`AlgHom.cliffordProdTensor_toProd_tmul_apply_tmul`: under
  {name}`CliffordAlgebra.prodEquiv`, the pure tensor $`a \mathbin{\hat{\otimes}} b` with $`b` of
  parity $`j` acts by $`\rho_1 a \gamma^j \otimes \rho_2 b`, sending $`e \otimes f` to
  $`(-1)^{i \cdot j} \cdot (\rho_1 a e \otimes \rho_2 b f)` for $`e` in the $`(-1)^i`-eigenspace of
  $`\gamma`.
* {forward}`AlgHom.map_mul_cliffordProdTensor_ι`: the tensor grading $`\gamma \otimes \gamma_2`
  anticommutes with every vector.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1 and §5.
* M. F. Atiyah, R. Bott and A. Shapiro, _Clifford modules_, Topology 3 (1964), §1.
-/

public section

open TensorProduct

namespace CliffordAlgebra

variable {R M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- {name}`CliffordAlgebra.toProd` sends a pure tensor $`x \mathbin{\hat{\otimes}} y` to the product
of the images of {lean}`x` and {lean}`y` under the two summand inclusions. -/
@[simp]
theorem toProd_tmul (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) (x : CliffordAlgebra Q₁)
    (y : CliffordAlgebra Q₂) :
    toProd Q₁ Q₂ (x ᵍ⊗ₜ y) =
      map (QuadraticMap.Isometry.inl Q₁ Q₂) x * map (QuadraticMap.Isometry.inr Q₁ Q₂) y := by
  rw [toProd, GradedTensorProduct.lift_tmul]

/-- {name}`CliffordAlgebra.prodEquiv` viewed as a linear equivalence onto the ordinary tensor
product {lean}`CliffordAlgebra Q₁ ⊗[R] CliffordAlgebra Q₂`. -/
noncomputable def prodTensorLinearEquiv (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    CliffordAlgebra (Q₁.prod Q₂) ≃ₗ[R] CliffordAlgebra Q₁ ⊗[R] CliffordAlgebra Q₂ :=
  (CliffordAlgebra.prodEquiv Q₁ Q₂).toLinearEquiv.trans
    (GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm

/-- The inverse of {name}`CliffordAlgebra.prodTensorLinearEquiv` sends a pure tensor
{lean}`a ⊗ₜ[R] b` to {lean}`toProd Q₁ Q₂ (a ᵍ⊗ₜ b)`. -/
@[simp]
theorem prodTensorLinearEquiv_symm_tmul (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)
    (a : CliffordAlgebra Q₁) (b : CliffordAlgebra Q₂) :
    (prodTensorLinearEquiv Q₁ Q₂).symm (a ⊗ₜ[R] b) = toProd Q₁ Q₂ (a ᵍ⊗ₜ b) := by
  simp [prodTensorLinearEquiv]

/-- {name}`CliffordAlgebra.prodTensorLinearEquiv` sends {lean}`toProd Q₁ Q₂ (a ᵍ⊗ₜ b)` to
{lean}`a ⊗ₜ[R] b`.
-/
theorem prodTensorLinearEquiv_toProd_tmul (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)
    (a : CliffordAlgebra Q₁) (b : CliffordAlgebra Q₂) :
    prodTensorLinearEquiv Q₁ Q₂ (toProd Q₁ Q₂ (a ᵍ⊗ₜ b)) = a ⊗ₜ[R] b := by
  rw [← prodTensorLinearEquiv_symm_tmul, LinearEquiv.apply_symm_apply]

/-- {name}`CliffordAlgebra.prodTensorLinearEquiv` sends
{lean}`map (QuadraticMap.Isometry.inl Q₁ Q₂) a * map (QuadraticMap.Isometry.inr Q₁ Q₂) b` to
{lean}`a ⊗ₜ[R] b`. -/
@[simp]
theorem prodTensorLinearEquiv_map_inl_mul_map_inr (Q₁ : QuadraticForm R M₁)
    (Q₂ : QuadraticForm R M₂) (a : CliffordAlgebra Q₁) (b : CliffordAlgebra Q₂) :
    prodTensorLinearEquiv Q₁ Q₂
        (map (QuadraticMap.Isometry.inl Q₁ Q₂) a * map (QuadraticMap.Isometry.inr Q₁ Q₂) b) =
      a ⊗ₜ[R] b := by
  rw [← toProd_tmul, prodTensorLinearEquiv_toProd_tmul]

end CliffordAlgebra

namespace AlgHom

open CliffordAlgebra

variable {R M₁ M₂ E F : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

variable (ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End R E) (γ : Module.End R E)
  (hγ : γ * γ = 1) (hγρ : ∀ v, γ * ρ₁ (ι Q₁ v) = -(ρ₁ (ι Q₁ v) * γ))
  (ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End R F)

/-- The operator $`c_1(v) \otimes 1 + \gamma \otimes c_2(w)` of a vector $`(v, w)`, before the
Clifford relation is checked. -/
private def cliffordProdTensorAux : M₁ × M₂ →ₗ[R] Module.End R (E ⊗[R] F) where
  toFun x := map (ρ₁ (ι Q₁ x.1)) 1 + map γ (ρ₂ (ι Q₂ x.2))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_add_left, map_add_right]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul_left, map_smul_right,
      RingHom.id_apply, smul_add]

include hγ hγρ in
private theorem cliffordProdTensorAux_mul_self (x : M₁ × M₂) :
    cliffordProdTensorAux ρ₁ γ ρ₂ x * cliffordProdTensorAux ρ₁ γ ρ₂ x =
      algebraMap R _ ((Q₁.prod Q₂) x) := by
  have h : TensorProduct.map (γ * ρ₁ (ι Q₁ x.1)) (ρ₂ (ι Q₂ x.2)) =
      -TensorProduct.map (ρ₁ (ι Q₁ x.1) * γ) (ρ₂ (ι Q₂ x.2)) :=
    eq_neg_of_add_eq_zero_left (by rw [← map_add_left, hγρ, neg_add_cancel, map_zero_left])
  simp only [cliffordProdTensorAux, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add,
    ← TensorProduct.map_mul, mul_one, one_mul, hγ, ← map_mul, ι_sq_scalar, AlgHom.commutes, h,
    QuadraticMap.prod_apply]
  simp only [Algebra.algebraMap_eq_smul_one, map_smul_left, map_smul_right, TensorProduct.map_one]
  module

/-- *The graded tensor product of Clifford modules.* If {lean}`ρ₁` makes {lean}`E` a module over
{lean}`CliffordAlgebra Q₁` with a grading operator {lean}`γ`, an involution anticommuting with every
vector, and {lean}`ρ₂` makes {lean}`F` a module over {lean}`CliffordAlgebra Q₂`, then the vector
$`(v, w)` of the orthogonal sum {lean}`Q₁.prod Q₂` acts on $`E \otimes F` by
$`c_1(v) \otimes 1 + \gamma \otimes c_2(w)` ({forward}`AlgHom.cliffordProdTensor_ι`). -/
noncomputable def cliffordProdTensor :
    CliffordAlgebra (Q₁.prod Q₂) →ₐ[R] Module.End R (E ⊗[R] F) :=
  CliffordAlgebra.lift (Q₁.prod Q₂)
    ⟨cliffordProdTensorAux ρ₁ γ ρ₂, cliffordProdTensorAux_mul_self ρ₁ γ hγ hγρ ρ₂⟩

/-- A vector $`(v, w)` acts on $`E \otimes F` by $`c_1(v) \otimes 1 + \gamma \otimes c_2(w)`. -/
theorem cliffordProdTensor_ι (x : M₁ × M₂) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) x) =
      (ρ₁ (ι Q₁ x.1)).rTensor F + map γ (ρ₂ (ι Q₂ x.2)) := by
  rw [cliffordProdTensor, lift_ι_apply]
  rfl

/-- On a pure tensor, $`c(v, w) (e \otimes f) = c_1(v) e \otimes f + \gamma e \otimes c_2(w) f`. -/
@[simp]
theorem cliffordProdTensor_ι_tmul (x : M₁ × M₂) (e : E) (f : F) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) x) (e ⊗ₜ f) =
      ρ₁ (ι Q₁ x.1) e ⊗ₜ f + γ e ⊗ₜ ρ₂ (ι Q₂ x.2) f := by
  simp [cliffordProdTensor_ι]

/-- A vector of the first summand acts through the first factor: $`c(v, 0) = c_1(v) \otimes 1`. -/
@[simp]
theorem cliffordProdTensor_ι_inl (v : M₁) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) (v, 0)) = (ρ₁ (ι Q₁ v)).rTensor F := by
  simp [cliffordProdTensor_ι]

/-- A vector of the second summand acts through the grading: $`c(0, w) = \gamma \otimes c_2(w)`. -/
@[simp]
theorem cliffordProdTensor_ι_inr (w : M₂) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) (0, w)) = map γ (ρ₂ (ι Q₂ w)) := by
  simp [cliffordProdTensor_ι]

/-- *The first Clifford algebra acts through the first factor*: an element {lean}`a` of
{lean}`CliffordAlgebra Q₁`, included along {name}`QuadraticMap.Isometry.inl`, acts by
$`\rho_1 a \otimes 1`. -/
@[simp]
theorem cliffordProdTensor_map_inl (a : CliffordAlgebra Q₁) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (map (QuadraticMap.Isometry.inl Q₁ Q₂) a) =
      (ρ₁ a).rTensor F := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.rTensor_smul, Module.End.one_eq_id,
      LinearMap.rTensor_id]
  | ι v => rw [map_apply_ι, QuadraticMap.Isometry.inl_apply, cliffordProdTensor_ι_inl]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, LinearMap.rTensor_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, LinearMap.rTensor_add]

/-- *Products of vectors of the second summand*: the product $`c(0, w_1) \cdots c(0, w_k)` acts by
$`\gamma^k \otimes c_2(w_1) \cdots c_2(w_k)`. -/
theorem cliffordProdTensor_map_inr_prod (l : List M₂) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂
        (map (QuadraticMap.Isometry.inr Q₁ Q₂) (l.map (ι Q₂)).prod) =
      map (γ ^ l.length) (ρ₂ (l.map (ι Q₂)).prod) := by
  induction l with
  | nil => simp [TensorProduct.map_one]
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, ih, map_apply_ι,
      QuadraticMap.Isometry.inr_apply, cliffordProdTensor_ι_inr, pow_succ', TensorProduct.map_mul]

/-- *The tensor product of graded modules is graded*: if {lean}`γ₂` is a grading operator of
{lean}`F`, anticommuting with every $`c_2(w)`, then the tensor grading $`\gamma \otimes \gamma_2`
anticommutes with every vector of {lean}`Q₁.prod Q₂`. It is an involution when {lean}`γ₂` is
({name}`TensorProduct.map_mul`). -/
theorem map_mul_cliffordProdTensor_ι (γ₂ : Module.End R F)
    (hγ₂ρ : ∀ w, γ₂ * ρ₂ (ι Q₂ w) = -(ρ₂ (ι Q₂ w) * γ₂)) (x : M₁ × M₂) :
    map γ γ₂ * cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) x) =
      -(cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (ι (Q₁.prod Q₂) x) * map γ γ₂) := by
  rw [eq_neg_iff_add_eq_zero, cliffordProdTensor_ι, LinearMap.rTensor, ← Module.End.one_eq_id]
  simp only [mul_add, add_mul, ← TensorProduct.map_mul, mul_one, one_mul]
  -- Collect the anticommutators `γ c₁(v) + c₁(v) γ` and `γ₂ c₂(w) + c₂(w) γ₂`, which vanish.
  rw [add_add_add_comm, ← map_add_left, ← map_add_right, hγρ, hγ₂ρ]
  simp

/-- *Products of {lean}`k` vectors of the second summand* act by $`\gamma^k \otimes \rho_2 (\cdot)`:
this extends {name}`AlgHom.cliffordProdTensor_map_inr_prod` to every element of the {lean}`k`-th
power of the vector subspace. -/
theorem cliffordProdTensor_map_inr_of_mem_pow {k : ℕ} {b : CliffordAlgebra Q₂}
    (hb : b ∈ LinearMap.range (ι Q₂) ^ k) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (map (QuadraticMap.Isometry.inr Q₁ Q₂) b) =
      map (γ ^ k) (ρ₂ b) := by
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, pow_zero]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul_right, TensorProduct.map_one]
  | add x y i _ _ hx hy => rw [map_add, map_add, hx, hy, map_add ρ₂, map_add_right]
  | mem_mul m hm i x _ hx =>
    obtain ⟨w, rfl⟩ := hm
    rw [map_mul, map_mul, hx, map_apply_ι, QuadraticMap.Isometry.inr_apply,
      cliffordProdTensor_ι_inr, ← TensorProduct.map_mul, pow_succ', map_mul]

include hγ in
/-- *Homogeneous elements of the second summand act through the grading*: an element {lean}`b` of
{lean}`CliffordAlgebra Q₂` of parity {lean}`j` acts on $`E \otimes F` by
$`\gamma^j \otimes \rho_2 b`, so even elements act by $`1 \otimes \rho_2 b` and odd elements by
$`\gamma \otimes \rho_2 b`. -/
theorem cliffordProdTensor_map_inr_of_mem_evenOdd {j : ZMod 2} {b : CliffordAlgebra Q₂}
    (hb : b ∈ evenOdd Q₂ j) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (map (QuadraticMap.Isometry.inr Q₁ Q₂) b) =
      map (γ ^ j.val) (ρ₂ b) := by
  induction b, hb using evenOdd_induction with
  | range_ι_pow v hv => exact cliffordProdTensor_map_inr_of_mem_pow ρ₁ γ hγ hγρ ρ₂ hv
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add ρ₂, map_add_right]
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    simp only [map_mul, hx, map_apply_ι, QuadraticMap.Isometry.inr_apply,
      cliffordProdTensor_ι_inr, ← TensorProduct.map_mul, hγ, one_mul]

include hγ in
/-- *The graded tensor product of Clifford modules is the Koszul-signed tensor action of
{name}`CliffordAlgebra.prodEquiv`.* Under Mathlib's identification {name}`CliffordAlgebra.prodEquiv`
of {lean}`CliffordAlgebra (Q₁.prod Q₂)` with the graded tensor product
$`\operatorname{evenOdd}(Q_1) \mathbin{\hat{\otimes}} \operatorname{evenOdd}(Q_2)`, whose inverse is
{name}`CliffordAlgebra.toProd`, the pure tensor $`a \mathbin{\hat{\otimes}} b` with {lean}`b` of
parity {lean}`j` acts on $`E \otimes F` by $`\rho_1 a \gamma^j \otimes \rho_2 b`. -/
theorem cliffordProdTensor_toProd_tmul (a : CliffordAlgebra Q₁) {j : ZMod 2}
    {b : CliffordAlgebra Q₂} (hb : b ∈ evenOdd Q₂ j) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (toProd Q₁ Q₂ (a ᵍ⊗ₜ b)) =
      map (ρ₁ a * γ ^ j.val) (ρ₂ b) := by
  rw [toProd_tmul, map_mul, cliffordProdTensor_map_inl,
    cliffordProdTensor_map_inr_of_mem_evenOdd ρ₁ γ hγ hγρ ρ₂ hb, LinearMap.rTensor,
    ← Module.End.one_eq_id, ← TensorProduct.map_mul, one_mul]

include hγ in
/-- *Koszul sign on homogeneous vectors.* If {lean}`b` has parity {lean}`j` in
{lean}`CliffordAlgebra Q₂` and {lean}`e` lies in the $`(-1)^i`-eigenspace of {lean}`γ` ($`i = 0` for
even, $`i = 1` for odd), then $`a \mathbin{\hat{\otimes}} b` acts on $`e \otimes f` by
$`(-1)^{i \cdot j} \cdot (\rho_1(a)(e) \otimes \rho_2(b)(f))`. -/
theorem cliffordProdTensor_toProd_tmul_apply_tmul (a : CliffordAlgebra Q₁) {j : ZMod 2}
    {b : CliffordAlgebra Q₂} (hb : b ∈ evenOdd Q₂ j) {i : ℕ} {e : E}
    (he : e ∈ γ.eigenspace ((-1 : R) ^ i)) (f : F) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ (toProd Q₁ Q₂ (a ᵍ⊗ₜ b)) (e ⊗ₜ f) =
      (-1 : R) ^ (i * j.val) • (ρ₁ a e ⊗ₜ ρ₂ b f) := by
  by_cases hne : e = 0
  · subst hne; simp
  · rw [cliffordProdTensor_toProd_tmul ρ₁ γ hγ hγρ ρ₂ a hb, map_tmul, mul_apply_eq_comp,
      Module.End.HasEigenvector.pow_apply ⟨he, hne⟩ j.val, ← pow_mul, map_smul, smul_tmul']

/-- {name}`AlgHom.cliffordProdTensor` depends only on the representations {lean}`ρ₁`, {lean}`ρ₂` and
the grading operator {lean}`γ`, not on the proofs of $`\gamma \cdot \gamma = 1` and anticommutation.
-/
theorem cliffordProdTensor_congr
    {ρ₁ ρ₁' : CliffordAlgebra Q₁ →ₐ[R] Module.End R E}
    {γ γ' : Module.End R E}
    {hγ : γ * γ = 1} {hγ' : γ' * γ' = 1}
    {hγρ : ∀ v, γ * ρ₁ (ι Q₁ v) = -(ρ₁ (ι Q₁ v) * γ)}
    {hγ'ρ : ∀ v, γ' * ρ₁' (ι Q₁ v) = -(ρ₁' (ι Q₁ v) * γ')}
    {ρ₂ ρ₂' : CliffordAlgebra Q₂ →ₐ[R] Module.End R F}
    (hρ₁ : ρ₁ = ρ₁') (hγ_eq : γ = γ') (hρ₂ : ρ₂ = ρ₂') :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ = cliffordProdTensor ρ₁' γ' hγ' hγ'ρ ρ₂' := by
  subst hρ₁ hγ_eq hρ₂
  rfl

end AlgHom
