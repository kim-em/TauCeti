/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Bialgebra.PSH.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint multiplication operators and primitive elements of a PSH-algebra

For an element $`x` of a PSH-algebra $`H`, the _adjoint multiplication operator_ $`x^*`, a
$`\mathbb{Z}`-linear map from $`H` to $`H`, is the adjoint of left multiplication by $`x` with
respect to the orthonormal form: $`\langle x^* y, z \rangle = \langle y, x \cdot z \rangle`. Since
comultiplication is adjoint to multiplication, it is the contraction
$`x^* y = (\langle x, - \rangle \otimes \operatorname{id})(\Delta(y))`, which is how it is defined
here; in the language of symmetric functions it is the skewing operator $`x^\perp`.

The operators $`\rho^*` for the primitive basis elements $`\rho` are the main tool of Zelevinsky's
structure theory. This file proves:

* a basis element $`\rho` of positive degree is primitive exactly when no product of two basis
  elements of positive degree has $`\rho` in its support;
* for a basis element $`\rho`, the operator $`\rho^*` has nonnegative coordinates on basis elements
  and lowers degrees by $`\deg \rho`;
* for a primitive element $`p`, the operator $`p^*` is a derivation; in a commutative PSH-algebra it
  is a $`\mathbb{Z}`-linear {name}`Derivation` of $`H` into itself;
* the Heisenberg (Weyl) relations: for primitive basis elements $`\rho \ne \rho'`, $`\rho^*`
  commutes with multiplication by $`\rho'`, while
  $`\rho^*(\rho \cdot x) = \rho \cdot \rho^*(x) + x`;
* every nonzero nonnegative combination of basis elements of positive degree is not killed by all
  the operators $`\rho^*` with $`\rho` a primitive basis element.

Along the way we identify the counit with pairing against $`1`.

## Main declarations

* {forward}`TauCeti.PSHAlgebra.adjoint`: the adjoint multiplication operators $`x \mapsto x^*`.
* {forward}`TauCeti.PSHAlgebra.inner_adjoint`:
  $`\langle x^* y, z \rangle = \langle y, x \cdot z \rangle`, and
  {forward}`TauCeti.PSHAlgebra.eq_adjoint_iff`, which characterizes $`x^*` by it.
* {forward}`TauCeti.PSHAlgebra.inner_one_left`: the counit is $`\langle 1, - \rangle`.
* {forward}`TauCeti.PSHAlgebra.isPrimitiveElem_basis_iff`: primitivity of a basis element in terms
  of the structure constants.
* {forward}`TauCeti.PSHAlgebra.adjoint_mul_of_isPrimitiveElem`,
  {forward}`TauCeti.PSHAlgebra.derivation`: $`p^*` is a derivation for primitive $`p`.
* {forward}`TauCeti.PSHAlgebra.adjoint_basis_basis_mul_of_ne`,
  {forward}`TauCeti.PSHAlgebra.adjoint_basis_basis_mul_self`: the Heisenberg relations.
* {forward}`TauCeti.PSHAlgebra.exists_isPrimitiveElem_adjoint_basis_ne_zero`,
  {forward}`TauCeti.PSHAlgebra.exists_isPrimitiveElem_adjoint_ne_zero`: positive-degree elements are
  detected by the operators $`\rho^*`.

## References

* A. V. Zelevinsky, _Representations of Finite Classical Groups: A Hopf Algebra Approach_,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, _Hopf Algebras in Combinatorics_, arXiv:1409.8356, Proposition 2.8.2
  and §3.2 (proof of Proposition 3.2.7).
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*}

section Semiring

variable [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- The form on $`H \otimes H` against the contraction of {lean}`w` by $`\langle x, - \rangle` in
the first factor.
-/
private theorem inner_lid_rTensor (x z : H) (w : H ⊗[ℤ] H) :
    P.inner (TensorProduct.lid ℤ H ((P.inner x).rTensor H w)) z = P.tensorInner (x ⊗ₜ z) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [P.inner_comm x a, P.inner_comm z b, mul_comm]
  | add w w' hw hw' => simp [hw, hw']

/-! ### The adjoint multiplication operators -/

/-- The adjoint multiplication operator $`x^*`, that is {lean}`P.adjoint` applied to $`x`,
characterized by $`\langle x^* y, z \rangle = \langle y, x \cdot z \rangle`
({forward}`inner_adjoint`). It is the contraction
$`(\langle x, - \rangle \otimes \operatorname{id}) \circ \Delta`, that is the matrix coefficient of
the regular comodule {lean}`H` attached to the functional $`\langle x, - \rangle`. -/
noncomputable def adjoint : H →ₗ[ℤ] Module.End ℤ H :=
  (Comodule.matrixCoefficientBilinear (R := ℤ) (C := H) (M := H)).comp P.inner

/-- {lean}`x* y` is the matrix coefficient of the regular comodule {lean}`H` at
$`\langle x, - \rangle` and {lean}`y`. -/
theorem adjoint_apply_eq_matrixCoefficient (x y : H) :
    P.adjoint x y = Comodule.matrixCoefficient (R := ℤ) (C := H) (P.inner x) y :=
  (rfl)

/-- The definition of $`x^*` as a contraction of $`\Delta y`. -/
theorem adjoint_apply (x y : H) :
    P.adjoint x y = TensorProduct.lid ℤ H ((P.inner x).rTensor H (Coalgebra.comul (R := ℤ) y)) :=
  (rfl)

/-- The defining property of $`x^*`: it is the adjoint of left multiplication by {lean}`x`. -/
@[simp]
theorem inner_adjoint (x y z : H) : P.inner (P.adjoint x y) z = P.inner y (x * z) := by
  rw [adjoint_apply, inner_lid_rTensor, P.inner_comm y, inner_mul]

/-- $`x^*` is the unique operator adjoint to left multiplication by {lean}`x`. -/
theorem eq_adjoint_iff {x : H} {f : Module.End ℤ H} :
    f = P.adjoint x ↔ ∀ y z, P.inner (f y) z = P.inner y (x * z) := by
  refine ⟨fun h y z => h ▸ P.inner_adjoint x y z, fun h => LinearMap.ext fun y =>
    P.ext_inner_right fun z => by rw [h, inner_adjoint]⟩

/-- The coordinates of {lean}`x* y`. -/
theorem repr_adjoint (x y : H) (γ : Ω) :
    P.basis.repr (P.adjoint x y) γ = P.inner y (x * P.basis γ) := by
  rw [← inner_basis_right, inner_adjoint]

/-- $`1^*` is the identity. -/
@[simp]
theorem adjoint_one : P.adjoint 1 = LinearMap.id :=
  (P.eq_adjoint_iff.2 fun y z => by simp).symm

/-- $`x \mapsto x^*` reverses products: $`(x \cdot y)^* = y^* \circ x^*`. -/
theorem adjoint_mul (x y : H) : P.adjoint (x * y) = P.adjoint y ∘ₗ P.adjoint x :=
  (P.eq_adjoint_iff.2 fun w z => by simp [inner_adjoint, mul_assoc]).symm

/-- The coordinates of $`\rho^* \beta` are the structure constants $`c(\rho, \gamma, \beta)`. -/
theorem repr_adjoint_basis (ρ β γ : Ω) :
    P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ =
      P.basis.repr (P.basis ρ * P.basis γ) β := by
  rw [repr_adjoint, inner_basis_left]

/-- $`\rho^*` has nonnegative coordinates on basis elements. -/
theorem repr_adjoint_basis_nonneg (ρ β γ : Ω) :
    0 ≤ P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ := by
  rw [repr_adjoint_basis]
  exact P.mul_repr_nonneg ρ γ β

/-- $`\rho^*` is homogeneous of degree $`-\deg \rho` on basis elements. -/
theorem repr_adjoint_basis_eq_zero_of_deg_ne {ρ β γ : Ω} (h : P.deg ρ + P.deg γ ≠ P.deg β) :
    P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ = 0 := by
  rw [repr_adjoint_basis]
  exact P.mul_repr_eq_zero_of_deg_ne h

/-! ### The counit -/

/-- The counit of a PSH-algebra is pairing against $`1`. -/
theorem inner_one_left (x : H) : P.inner 1 x = Coalgebra.counit (R := ℤ) x := by
  -- The counit of the matrix coefficient `1* x = x` is `⟪1, x⟫`.
  have h := Comodule.counit_matrixCoefficient (R := ℤ) (C := H) (P.inner 1) x
  rwa [← adjoint_apply_eq_matrixCoefficient, adjoint_one, LinearMap.id_apply, eq_comm] at h

/-- The counit vanishes on basis elements other than $`1`. -/
theorem counit_basis_of_ne {α : Ω} (hα : α ≠ P.one) :
    Coalgebra.counit (R := ℤ) (P.basis α) = 0 := by
  rw [← inner_one_left, ← P.basis_one, inner_basis_left, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hα.symm]

/-- $`x^* 1 = \varepsilon(x) \cdot 1`. -/
@[simp]
theorem adjoint_apply_one (x : H) : P.adjoint x 1 = Coalgebra.counit (R := ℤ) x • 1 :=
  P.ext_inner_right fun z => by
    simp [inner_adjoint, inner_one_left, Bialgebra.counit_mul]

/-! ### Primitive basis elements -/

/-- A basis element {lean}`ρ` is primitive exactly when it has positive degree and no product of two
basis elements of positive degree has {lean}`ρ` in its support. -/
theorem isPrimitiveElem_basis_iff {ρ : Ω} :
    Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ↔
      0 < P.deg ρ ∧ ∀ α β : Ω, 0 < P.deg α → 0 < P.deg β →
        P.basis.repr (P.basis α * P.basis β) ρ = 0 := by
  classical
  constructor
  · intro hρ
    have hρ1 : ρ ≠ P.one := by
      rintro rfl
      simpa [P.basis_one] using hρ.counit_eq_zero
    refine ⟨P.deg_pos_iff.2 hρ1, fun α β hα hβ => ?_⟩
    have h := congr((P.basis.tensorProduct P.basis).repr $(hρ.comul_eq_tmul_add_tmul) (α, β))
    rw [P.comul_repr] at h
    rw [h]
    simp [Module.Basis.tensorProduct_repr_tmul_apply, Finsupp.single_apply,
      P.deg_pos_iff.1 hα, P.deg_pos_iff.1 hβ]
  · rintro ⟨hρ, h⟩
    have hρ1 := P.deg_pos_iff.1 hρ
    refine ⟨P.counit_basis_of_ne hρ1, (P.basis.tensorProduct P.basis).ext_elem fun ⟨α, β⟩ => ?_⟩
    rw [P.comul_repr]
    simp only [map_add, add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_one, Module.Basis.repr_self]
    rcases eq_or_ne α P.one with rfl | hα
    · rw [P.basis_one, one_mul, Module.Basis.repr_self]
      simp [Finsupp.single_apply, hρ1, eq_comm]
    rcases eq_or_ne β P.one with rfl | hβ
    · rw [P.basis_one, mul_one, Module.Basis.repr_self]
      simp [Finsupp.single_apply, hρ1, eq_comm]
    rw [h α β (P.deg_pos_iff.2 hα) (P.deg_pos_iff.2 hβ)]
    simp [Finsupp.single_apply, hα, hβ, eq_comm]

/-- For a basis element {lean}`ρ` of positive degree and a primitive basis element
$`\rho' \ne \rho`, $`\rho^* \rho' = 0`. -/
theorem adjoint_basis_basis_of_ne {ρ ρ' : Ω} (hρ : 0 < P.deg ρ)
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ')) (hne : ρ ≠ ρ') :
    P.adjoint (P.basis ρ) (P.basis ρ') = 0 := by
  obtain ⟨-, h⟩ := P.isPrimitiveElem_basis_iff.1 hρ'
  refine P.basis.ext_elem fun γ => ?_
  rw [repr_adjoint_basis, map_zero, zero_apply]
  rcases eq_or_ne γ P.one with rfl | hγ
  · rw [P.basis_one, mul_one, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  · exact h ρ γ hρ (P.deg_pos_iff.2 hγ)

/-- For a primitive basis element {lean}`ρ`, $`\rho^* \rho = 1`. -/
@[simp]
theorem adjoint_basis_basis_self {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) :
    P.adjoint (P.basis ρ) (P.basis ρ) = 1 := by
  obtain ⟨hρ0, h⟩ := P.isPrimitiveElem_basis_iff.1 hρ
  refine P.basis.ext_elem fun γ => ?_
  rw [repr_adjoint_basis, ← P.basis_one, Module.Basis.repr_self]
  rcases eq_or_ne γ P.one with rfl | hγ
  · rw [P.basis_one, mul_one, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_same]
  · rw [h ρ γ hρ0 (P.deg_pos_iff.2 hγ), Finsupp.single_eq_of_ne hγ]

/-! ### Primitive elements act by derivations -/

/-- The tensor version of {name}`inner_adjoint`:
$`\langle a \otimes b, (u \otimes v) \cdot W \rangle = \langle u^* a \otimes v^* b, W \rangle`. -/
theorem tensorInner_tmul_mul (a b u v : H) (W : H ⊗[ℤ] H) :
    P.tensorInner (a ⊗ₜ b) ((u ⊗ₜ v) * W) = P.tensorInner (P.adjoint u a ⊗ₜ P.adjoint v b) W := by
  induction W using TensorProduct.inductionOn with
  | tmul w w' => simp [Algebra.TensorProduct.tmul_mul_tmul, inner_adjoint]
  | add W W' hW hW' => simp [mul_add, hW, hW']

/-- *Leibniz rule.* For a primitive element {lean}`p`, the operator $`p^*` is a derivation. -/
theorem adjoint_mul_of_isPrimitiveElem {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) (x y : H) :
    P.adjoint p (x * y) = P.adjoint p x * y + x * P.adjoint p y :=
  -- Pair against `z`: `⟪x * y, p * z⟫ = ⟪x ⊗ y, (1 ⊗ p + p ⊗ 1) * Δ z⟫`.
  P.ext_inner_right fun z => by
    simp [inner_mul, Bialgebra.comul_mul, hp.comul_eq_tmul_add_tmul, add_mul,
      tensorInner_tmul_mul, add_comm]

/-- *Heisenberg relation* for distinct primitive basis elements: $`\rho^*` commutes with
multiplication by {lean}`ρ'`. -/
theorem adjoint_basis_basis_mul_of_ne {ρ ρ' : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ')) (hne : ρ ≠ ρ') (x : H) :
    P.adjoint (P.basis ρ) (P.basis ρ' * x) = P.basis ρ' * P.adjoint (P.basis ρ) x := by
  rw [P.adjoint_mul_of_isPrimitiveElem hρ,
    P.adjoint_basis_basis_of_ne (P.isPrimitiveElem_basis_iff.1 hρ).1 hρ' hne, zero_mul, zero_add]

/-- *Heisenberg relation* for a primitive basis element:
$`\rho^*(\rho \cdot x) = \rho \cdot \rho^*(x) + x`. -/
theorem adjoint_basis_basis_mul_self {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (x : H) : P.adjoint (P.basis ρ) (P.basis ρ * x) = P.basis ρ * P.adjoint (P.basis ρ) x + x := by
  rw [P.adjoint_mul_of_isPrimitiveElem hρ, P.adjoint_basis_basis_self hρ, one_mul, add_comm]

/-! ### Exhaustion by the primitive adjoint operators -/

/-- Every basis element of positive degree is moved by $`\rho^*` for some primitive basis element
$`\rho`. -/
theorem exists_isPrimitiveElem_adjoint_basis_ne_zero {α : Ω} (hα : 0 < P.deg α) :
    ∃ ρ, Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ∧ P.adjoint (P.basis ρ) (P.basis α) ≠ 0 := by
  induction hN : P.deg α using Nat.strong_induction_on generalizing α with
  | _ N ih =>
  by_cases hprim : Bialgebra.IsPrimitiveElem ℤ (P.basis α)
  · refine ⟨α, hprim, ?_⟩
    rw [P.adjoint_basis_basis_self hprim, ← P.basis_one]
    exact P.basis.ne_zero _
  -- Otherwise `α` occurs in a product `β * γ` of basis elements of positive degree.
  obtain ⟨β, γ, hβ, hγ, hβγ⟩ : ∃ β γ : Ω, 0 < P.deg β ∧ 0 < P.deg γ ∧
      P.basis.repr (P.basis β * P.basis γ) α ≠ 0 := by
    by_contra! h
    exact hprim (P.isPrimitiveElem_basis_iff.2 ⟨hα, h⟩)
  have hdeg : P.deg β + P.deg γ = P.deg α := by
    by_contra hne
    exact hβγ (P.mul_repr_eq_zero_of_deg_ne hne)
  -- By induction some `ρ*` moves `γ`, so `ρ * δ` contains `γ` for some basis element `δ`.
  obtain ⟨ρ, hρ, hργ⟩ := ih (P.deg γ) (by omega) hγ rfl
  obtain ⟨δ, hδ⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ P.basis.repr.injective).2 hργ)
  rw [zero_apply, repr_adjoint_basis] at hδ
  refine ⟨ρ, hρ, fun h0 => ?_⟩
  -- Then `⟪ρ* α, β * δ⟫ = ⟪β* α, ρ * δ⟫ > 0`, since both share `γ` in their supports.
  have hpos : 0 < P.inner (P.adjoint (P.basis β) (P.basis α)) (P.basis ρ * P.basis δ) :=
    P.inner_pos (P.repr_adjoint_basis_nonneg β α) (P.mul_repr_nonneg ρ δ)
      (α := γ) (by rw [repr_adjoint_basis]; exact (P.mul_repr_nonneg β γ α).lt_of_ne' hβγ)
      ((P.mul_repr_nonneg ρ δ γ).lt_of_ne' hδ)
  rw [inner_adjoint, ← mul_assoc, P.mul_comm (P.basis β), mul_assoc, ← inner_adjoint, h0,
    LinearMap.map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

/-- *Exhaustion.* A nonzero element with nonnegative coordinates supported in positive degrees
is moved by $`\rho^*` for some primitive basis element $`\rho`. -/
theorem exists_isPrimitiveElem_adjoint_ne_zero {x : H} (hx : x ≠ 0)
    (hnonneg : ∀ α, 0 ≤ P.basis.repr x α) (hone : P.basis.repr x P.one = 0) :
    ∃ ρ, Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ∧ P.adjoint (P.basis ρ) x ≠ 0 := by
  obtain ⟨α, hα⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ P.basis.repr.injective).2 hx)
  rw [zero_apply] at hα
  have hα1 : α ≠ P.one := by rintro rfl; exact hα hone
  obtain ⟨ρ, hρ, hρα⟩ := P.exists_isPrimitiveElem_adjoint_basis_ne_zero (P.deg_pos_iff.2 hα1)
  obtain ⟨δ, hδ⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ P.basis.repr.injective).2 hρα)
  rw [zero_apply, repr_adjoint_basis] at hδ
  refine ⟨ρ, hρ, fun h0 => ?_⟩
  -- `⟪ρ* x, δ⟫ = ⟪x, ρ * δ⟫ > 0`, since both `x` and `ρ * δ` contain `α`.
  have hpos : 0 < P.inner x (P.basis ρ * P.basis δ) :=
    P.inner_pos hnonneg (P.mul_repr_nonneg ρ δ) ((hnonneg α).lt_of_ne' hα)
      ((P.mul_repr_nonneg ρ δ α).lt_of_ne' hδ)
  rw [← inner_adjoint, h0, LinearMap.map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

end Semiring

/-! ### The bundled derivation -/

section CommSemiring

variable [CommSemiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- For a primitive element {lean}`p` of a commutative PSH-algebra, $`p^*` as a {name}`Derivation`.
-/
noncomputable def derivation {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) : Derivation ℤ H H where
  toLinearMap := P.adjoint p
  map_one_eq_zero' := by rw [adjoint_apply_one, hp.counit_eq_zero, zero_smul]
  leibniz' a b := by
    rw [P.adjoint_mul_of_isPrimitiveElem hp, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

@[simp]
theorem derivation_apply {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) (x : H) :
    P.derivation hp x = P.adjoint p x :=
  (rfl)

end CommSemiring

end PSHAlgebra

end TauCeti
