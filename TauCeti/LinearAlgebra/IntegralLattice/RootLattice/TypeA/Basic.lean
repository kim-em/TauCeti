/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import scripts.DocRoles

set_option doc.verso true

/-!
# The root lattice of type $`A_n` and its discriminant form

The positive root lattice of type $`A_n` is the rank-$`n` integral lattice whose Gram matrix in the
simple-root basis is the Cartan matrix {forward_lean}`CartanMatrix.A n`. This file constructs it
inside {forward_lean}`Fin n → ℚ`, proves it even and nondegenerate, with minimum $`2` when
$`n \ge 1`, and computes its discriminant form:

```
det Aₙ = n + 1,   A_{Aₙ} ≃+ ℤ/(n+1),   q(ω₁) = n / (2 (n + 1)),   b(ω₁, ω₁) = n / (n + 1).
```

The generator is the class of the first fundamental weight $`\omega_1`, written in the simple-root
coordinates $`\omega_1 = \sum_j \frac{n - j}{n + 1} \alpha_j` that the inverse Cartan matrix
dictates. Those coordinates are verified against the lattice, not assumed:
{forward (full := TauCeti.IntegralLattice.form_typeAFundamentalWeight_simpleRoot)}`form_typeAFundamentalWeight_simpleRoot`
proves $`\langle\omega_1, \alpha_i\rangle = \delta_{i,0}` directly from the row combinations of
{forward_lean}`CartanMatrix.A n`, which then gives $`\langle\omega_1, \omega_1\rangle = n / (n + 1)`
and hence the displayed half-norm value. When $`n > 0`, the class of $`\omega_1` has additive order
exactly $`n + 1` because its last simple-root coordinate is $`1 / (n + 1)`; at rank zero, the order
statement is trivial. The discriminant group has that same order, so $`\omega_1` generates.

The half-norm convention used here is $`q_L(x) = \langle x,x\rangle / 2` in
$`\mathbb{Q}/\mathbb{Z}`. Nikulin's full-norm value for this row is $`n / (n + 1)`.

Those values determine the finite quadratic module, not merely the group: since $`\omega_1`
generates, the quadratic value $`k^2 n / (2 (n + 1))` of $`k \cdot \omega_1` and the pairing
$`j k n / (n + 1)` of $`j \cdot \omega_1` with $`k \cdot \omega_1` are recorded for every integer
multiple, and the resulting form is identified with the cyclic model
{forward}`TauCeti.IntegralLattice.typeAStandardQuadraticModule` on $`\mathbb{Z}/(n+1)` whose
generator carries $`n / (2 (n + 1))`. That identification is an isometry of finite quadratic
modules, so it also transports nondegeneracy from the discriminant form of the nondegenerate lattice
to the model.

The identification of this simple-root model with the classical coordinate model
$`\{x \in \mathbb{Z}^{n+1} \mid \sum_i x_i = 0\}` is in
{module -checked}`TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum`.

## Main declarations

* {forward}`TauCeti.IntegralLattice.typeARootLattice`: the lattice, with Gram matrix
  {forward_lean}`CartanMatrix.A n`.
* {forward}`TauCeti.IntegralLattice.form_typeASimpleRoot_typeASimpleRoot`: its simple-root Gram
  matrix is {forward_lean}`CartanMatrix.A n`.
* {forward}`TauCeti.IntegralLattice.sum_smul_typeASimpleRoot`: every vector is the combination of
  the simple roots with its own coordinates.
* {forward}`TauCeti.IntegralLattice.typeASimpleRootBasis`: the simple roots as a $`\mathbb{Z}`-basis
  of the lattice.
* {forward}`TauCeti.IntegralLattice.isEven_typeARootLattice`: it is even.
* {forward}`TauCeti.IntegralLattice.isPosDef_typeARootLattice`: it is positive definite.
* {forward}`TauCeti.IntegralLattice.determinant_typeARootLattice`: its determinant is $`n + 1`.
* {forward}`TauCeti.IntegralLattice.minimum_typeARootLattice`: for $`n \ge 1` its minimum is $`2`.
* {forward}`TauCeti.IntegralLattice.typeAFundamentalWeight`: the first fundamental weight
  $`\omega_1`.
* {forward}`TauCeti.IntegralLattice.typeAFundamentalWeightClass`: its class in the discriminant
  group.
* {forward}`TauCeti.IntegralLattice.mk_eq_zsmul_typeAFundamentalWeightClass_iff`: a dual vector lies
  in the class $`k \omega_1` exactly when it differs from $`k \omega_1` by a lattice vector.
* {forward}`TauCeti.IntegralLattice.form_typeAFundamentalWeight_self`:
  $`\langle\omega_1, \omega_1\rangle = n / (n + 1)`.
* {forward}`TauCeti.IntegralLattice.addOrderOf_typeAFundamentalWeightClass`: the class of
  $`\omega_1` has order $`n + 1`.
* {forward}`TauCeti.IntegralLattice.zmultiples_typeAFundamentalWeightClass`: that class generates
  the discriminant group.
* {forward}`TauCeti.IntegralLattice.typeADiscriminantGroupEquiv`: the resulting isomorphism
  $`\operatorname{ZMod}(n + 1) \simeq_{+} A_{A_n}`.
* {forward}`TauCeti.IntegralLattice.typeADiscriminantGroupEquiv_apply`: it carries the label $`a` to
  the class $`\operatorname{val}(a) \cdot \omega_1`.
* {forward}`TauCeti.IntegralLattice.discriminantQuadraticMap_typeAFundamentalWeightClass`:
  $`q(\omega_1) = n / (2 (n + 1))`.
* {forward}`TauCeti.IntegralLattice.discriminantPairing_typeAFundamentalWeightClass`:
  $`b(\omega_1, \omega_1) = n / (n + 1)`.
* {forward}`TauCeti.IntegralLattice.discriminantQuadraticMap_zsmul_typeAFundamentalWeightClass`: the
  quadratic value on every multiple of $`\omega_1`.
* {forward}`TauCeti.IntegralLattice.discriminantPairing_zsmul_typeAFundamentalWeightClass`: the
  pairing on every pair of multiples of $`\omega_1`.
* {forward}`TauCeti.IntegralLattice.typeAStandardQuadraticModule`: the cyclic model on
  $`\mathbb{Z}/(n+1)`.
* {forward}`TauCeti.IntegralLattice.typeAOneZModStandardIsometry`: the identity comparison between
  the $`A_1` alphabet and the standard binary quadratic alphabet.
* {forward}`TauCeti.IntegralLattice.typeAStandardQuadraticModule_one_quadratic`: the $`A_1`
  quadratic value on each binary residue.
* {forward}`TauCeti.IntegralLattice.typeADiscriminantQuadraticIsometry`: the model is the
  discriminant quadratic module of the $`A_n` root lattice.
* {forward}`TauCeti.IntegralLattice.isNondegenerate_typeAStandardQuadraticModule`: the model is
  nondegenerate.

## References

* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_, §1.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §6.1.
-/

public section

namespace TauCeti

namespace IntegralLattice

open Finset

variable (n : ℕ)

/-! ## The lattice -/

/-- The positive root lattice of type $`A_n`: the rank-{lean}`n` integral lattice on
{lean}`Fin n → ℚ` whose Gram matrix in the standard basis of simple roots is
{lean}`CartanMatrix.A n`. -/
noncomputable def typeARootLattice : IntegralLattice (Fin n → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin n)) (CartanMatrix.A n) (CartanMatrix.A_isSymm n)

/-- *The type $`A_n` root lattice is positive definite*, its Gram matrix being the positive
definite Cartan matrix of the type. -/
theorem isPosDef_typeARootLattice : (typeARootLattice n).IsPosDef :=
  (isPosDef_ofGramMatrix_iff _ _ _).mpr (posDef_map_intCast_cartanMatrix_A n)

/-- The {lean}`i`-th simple root of the type $`A_n` root lattice, as a vector of the ambient space.

This is sealed rather than an abbreviation (a {attr}`reducible` definition): reducibility would
let {name}`Pi.basisFun_apply` rewrite underneath it, taking the Gram-matrix and pairing lemmas
below out of {tactic}`simp` normal form. -/
noncomputable def typeASimpleRoot (i : Fin n) : Fin n → ℚ := Pi.basisFun ℚ (Fin n) i

/-- The {lean}`i`-th simple root is the {lean}`i`-th standard coordinate vector. -/
@[simp]
theorem typeASimpleRoot_apply (i j : Fin n) :
    typeASimpleRoot n i j = if j = i then 1 else 0 := by
  simp [typeASimpleRoot, Pi.single_apply]

theorem typeASimpleRoot_eq_basisFun (i : Fin n) :
    typeASimpleRoot n i = Pi.basisFun ℚ (Fin n) i := (rfl)

variable {n} in
/-- Every vector of the ambient space is the combination of the simple roots with its own
coordinates as coefficients. -/
theorem sum_smul_typeASimpleRoot (x : Fin n → ℚ) : ∑ j, x j • typeASimpleRoot n j = x := by
  ext k
  simp [Finset.sum_apply]

/-- The form of the type $`A_n` root lattice, expanded in the standard coordinates. -/
theorem typeARootLattice_form_apply (x y : Fin n → ℚ) :
    (typeARootLattice n).form x y =
      ∑ i, ∑ j, x i * ((CartanMatrix.A n i j : ℤ) : ℚ) * y j := by
  -- `ofGramMatrix` and its `form` lemma are stated with classical decidability, so the
  -- `Matrix.toBilin` rewrite has to elaborate against the same instance.
  let _ : DecidableEq (Fin n) := Classical.decEq _
  rw [typeARootLattice, ofGramMatrix_form, Matrix.toBilin_apply]
  simp [Pi.basisFun_repr]

/-- Pairing an arbitrary vector against a simple root collapses the double sum to a single one. -/
theorem typeARootLattice_form_simpleRoot (x : Fin n → ℚ) (i : Fin n) :
    (typeARootLattice n).form x (typeASimpleRoot n i) =
      ∑ k, x k * ((CartanMatrix.A n k i : ℤ) : ℚ) := by
  classical
  rw [typeARootLattice_form_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [typeASimpleRoot_apply]

/-- *The Gram matrix of the type $`A_n` root lattice in its simple-root basis is the Cartan
matrix {lean}`CartanMatrix.A n`.* -/
@[simp]
theorem form_typeASimpleRoot_typeASimpleRoot (i j : Fin n) :
    (typeARootLattice n).form (typeASimpleRoot n i) (typeASimpleRoot n j) =
      ((CartanMatrix.A n i j : ℤ) : ℚ) := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ))
    (integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin n)) (CartanMatrix.A n)
      (CartanMatrix.A_isSymm n) i j)
  simpa only [integralForm_cast, ofGramMatrix.coe_basis, typeARootLattice,
    typeASimpleRoot_eq_basisFun] using h

/-- A vector belongs to the type $`A_n` root lattice exactly when all of its simple-root
coordinates are integers. -/
@[simp]
theorem mem_typeARootLattice_carrier_iff (x : Fin n → ℚ) :
    x ∈ (typeARootLattice n).carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
  classical
  rw [typeARootLattice, ofGramMatrix_carrier, Module.Basis.mem_span_iff_repr_mem]
  simp [Pi.basisFun_repr]

/-- The simple roots, as a $`\mathbb{Z}`-basis of the type $`A_n` root lattice. -/
noncomputable def typeASimpleRootBasis : Module.Basis (Fin n) ℤ (typeARootLattice n) :=
  ofGramMatrix.basis (Pi.basisFun ℚ (Fin n)) (CartanMatrix.A n) (CartanMatrix.A_isSymm n)

@[simp]
theorem coe_typeASimpleRootBasis_apply (i : Fin n) :
    (typeASimpleRootBasis n i : Fin n → ℚ) = typeASimpleRoot n i :=
  ofGramMatrix.coe_basis _ _ _ i

/-- The Gram matrix of the type $`A_n` root lattice in its simple-root basis is
{lean}`CartanMatrix.A n`. -/
@[simp]
theorem gramMatrix_typeASimpleRootBasis :
    (typeARootLattice n).gramMatrix (typeASimpleRootBasis n) = CartanMatrix.A n :=
  gramMatrix_ofGramMatrix _ _ _

noncomputable instance instIsNondegenerateTypeARootLattice :
    (typeARootLattice n).IsNondegenerate := by
  refine isNondegenerate_ofGramMatrix _ _ _ ?_
  convert (isFiniteType_cartanMatrix_A n).det_ne_zero

/-- The type $`A_n` root lattice is even: every diagonal Cartan entry is $`2`. -/
theorem isEven_typeARootLattice : (typeARootLattice n).IsEven := by
  rw [typeARootLattice, isEven_ofGramMatrix_iff]
  intro i
  rw [← chainEntry_eq_cartanMatrix_A, chainEntry_self]
  exact even_two

/-- *The determinant of the type $`A_n` root lattice is $`n + 1`.* -/
@[simp]
theorem determinant_typeARootLattice : (typeARootLattice n).determinant = (n : ℤ) + 1 := by
  rw [typeARootLattice, determinant_ofGramMatrix]
  convert CartanMatrix.A_det n

/-- The discriminant of the type $`A_n` root lattice is $`n + 1`. -/
@[simp]
theorem discriminant_typeARootLattice : (typeARootLattice n).discriminant = n + 1 := by
  rw [discriminant_def, determinant_typeARootLattice]
  omega

/-- *The discriminant group of the type $`A_n` root lattice has order $`n + 1`.* -/
@[simp]
theorem natCard_discriminantGroup_typeARootLattice :
    Nat.card (typeARootLattice n).DiscriminantGroup = n + 1 := by
  rw [natCard_discriminantGroup, discriminant_typeARootLattice]

/-- For $`n \ge 1` the minimum of the type $`A_n` root lattice is $`2`: the lattice is even, and a
simple root has norm $`2`. -/
@[simp]
theorem minimum_typeARootLattice (hn : n ≠ 0) : (typeARootLattice n).minimum = 2 :=
  (isPosDef_typeARootLattice n).minimum_eq_two (isEven_typeARootLattice n)
    (x := typeASimpleRootBasis n ⟨0, Nat.pos_of_ne_zero hn⟩) <| by
      rw [integralNorm_apply, ← gramMatrix_apply, gramMatrix_typeASimpleRootBasis]
      simp [CartanMatrix.A]

/-! ## The first fundamental weight -/

/-- The first fundamental weight of type $`A_n`, in simple-root coordinates:
$`\omega_1 = \sum_j \frac{n - j}{n + 1} \alpha_j`. -/
noncomputable def typeAFundamentalWeight : Fin n → ℚ :=
  fun j ↦ ((n : ℚ) - j.val) / ((n : ℚ) + 1)

@[simp]
theorem typeAFundamentalWeight_apply (j : Fin n) :
    typeAFundamentalWeight n j = ((n : ℚ) - j.val) / ((n : ℚ) + 1) := (rfl)

variable {n}

private theorem natCast_add_one_ne_zero : ((n : ℚ) + 1) ≠ 0 := by positivity

/-- The row combination of {lean}`CartanMatrix.A n` against the fundamental-weight coordinates. -/
private theorem sum_chainEntry_mul_weight (i : ℕ) (hin : i < n) :
    ∑ k ∈ range n, ((chainEntry i k : ℤ) : ℚ) * (((n : ℚ) - k) / ((n : ℚ) + 1)) =
      if i = 0 then 1 else 0 := by
  have hn : ((n : ℚ) + 1) ≠ 0 := natCast_add_one_ne_zero
  have hweight : ∀ k : ℕ,
      ((n : ℚ) - k) / ((n : ℚ) + 1) =
        (-1 / ((n : ℚ) + 1)) * (k : ℚ) + (n : ℚ) / ((n : ℚ) + 1) := by
    intro k
    field_simp
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hweight],
    sum_range_chainEntry_mul_affine hin]
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, Nat.zero_add]
    by_cases hn_one : 1 = n
    · subst n
      norm_num
    · simp only [hn_one, ite_false]
      field_simp
      ring
  · simp only [hi, ite_false]
    by_cases hend : i + 1 = n
    · simp only [hend, ite_true]
      field_simp
      ring
    · simp only [hend, ite_false]

variable (n)

/-- *The first fundamental weight pairs to $`1` with the first simple root and to $`0` with the
others.* -/
@[simp]
theorem form_typeAFundamentalWeight_simpleRoot (i : Fin n) :
    (typeARootLattice n).form (typeAFundamentalWeight n) (typeASimpleRoot n i) =
      if i.val = 0 then 1 else 0 := by
  classical
  rw [typeARootLattice_form_simpleRoot]
  have hconv : (∑ k, (typeAFundamentalWeight n) k * ((CartanMatrix.A n k i : ℤ) : ℚ)) =
      ∑ k ∈ range n, ((chainEntry i.val k : ℤ) : ℚ) *
        (((n : ℚ) - k) / ((n : ℚ) + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ ((chainEntry i.val k : ℤ) : ℚ) * (((n : ℚ) - k) / ((n : ℚ) + 1))) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← chainEntry_eq_cartanMatrix_A, chainEntry_comm]
    simp only [typeAFundamentalWeight]
    ring
  rw [hconv]
  exact sum_chainEntry_mul_weight i.val i.isLt

/-- *The self-pairing of the first fundamental weight is $`n / (n + 1)`.* -/
@[simp]
theorem form_typeAFundamentalWeight_self :
    (typeARootLattice n).form (typeAFundamentalWeight n) (typeAFundamentalWeight n) =
      (n : ℚ) / ((n : ℚ) + 1) := by
  classical
  nth_rewrite 2 [← sum_smul_typeASimpleRoot (typeAFundamentalWeight n)]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, form_typeAFundamentalWeight_simpleRoot]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [typeAFundamentalWeight]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ## The discriminant group -/

/-- The first fundamental weight lies in the dual lattice: it pairs integrally with every simple
root, hence with the whole lattice. -/
theorem typeAFundamentalWeight_mem_dualCarrier :
    typeAFundamentalWeight n ∈ (typeARootLattice n).dualCarrier := by
  classical
  rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  rw [typeARootLattice, ofGramMatrix_carrier] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← typeASimpleRoot_eq_basisFun, form_typeAFundamentalWeight_simpleRoot]
      split_ifs
      · exact Submodule.mem_one.mpr ⟨1, by norm_num⟩
      · exact Submodule.mem_one.mpr ⟨0, by norm_num⟩
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha =>
      rw [map_zsmul]
      exact Submodule.smul_mem (1 : Submodule ℤ ℚ) c ha

/-- The first fundamental weight, as a vector of the dual lattice. -/
noncomputable def typeAFundamentalWeightDual : (typeARootLattice n).dualCarrier :=
  ⟨typeAFundamentalWeight n, typeAFundamentalWeight_mem_dualCarrier n⟩

@[simp]
theorem coe_typeAFundamentalWeightDual :
    (typeAFundamentalWeightDual n : Fin n → ℚ) = typeAFundamentalWeight n := (rfl)

/-- The discriminant class of the first fundamental weight. -/
noncomputable def typeAFundamentalWeightClass :
    (typeARootLattice n).DiscriminantGroup :=
  Submodule.Quotient.mk (typeAFundamentalWeightDual n)

/-- The class of the chosen dual fundamental weight is the fundamental-weight class. -/
@[simp]
theorem mk_typeAFundamentalWeightDual :
    Submodule.Quotient.mk (typeAFundamentalWeightDual n) = typeAFundamentalWeightClass n :=
  (rfl)

variable {n} in
/-- A dual vector lies in the class $`k \omega_1` exactly when it differs from $`k \omega_1` by a
vector of the root lattice. -/
theorem mk_eq_zsmul_typeAFundamentalWeightClass_iff (x : (typeARootLattice n).dualCarrier)
    (k : ℤ) :
    (Submodule.Quotient.mk x : (typeARootLattice n).DiscriminantGroup) =
        k • typeAFundamentalWeightClass n ↔
      (x : Fin n → ℚ) - k • typeAFundamentalWeight n ∈ (typeARootLattice n).carrier := by
  rw [typeAFundamentalWeightClass, ← Submodule.Quotient.mk_smul, discriminantGroup_mk_eq_iff,
    Submodule.coe_sub, Submodule.coe_smul, coe_typeAFundamentalWeightDual]

/-- *An integer multiple of the first fundamental weight lies in the root lattice exactly when
$`n + 1` divides it*.  For $`n > 0`, this is forced by the last simple-root coordinate
$`1 / (n + 1)` of $`\omega_1`; at rank zero, the result is trivial. -/
theorem zsmul_typeAFundamentalWeightClass_eq_zero_iff (k : ℤ) :
    k • typeAFundamentalWeightClass n = 0 ↔ ((n : ℤ) + 1) ∣ k := by
  classical
  have hn : ((n : ℚ) + 1) ≠ 0 := natCast_add_one_ne_zero
  rw [typeAFundamentalWeightClass, ← Submodule.Quotient.mk_smul,
    discriminantGroup_mk_eq_zero_iff, mem_typeARootLattice_carrier_iff]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · obtain ⟨z, hz⟩ := h ⟨n - 1, by omega⟩
      refine ⟨z, ?_⟩
      have hcoord : ((n : ℚ) - ((n - 1 : ℕ) : ℚ)) = 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
        ring
      simp only [typeAFundamentalWeightDual, SetLike.val_smul, Pi.smul_apply,
        typeAFundamentalWeight, zsmul_eq_mul, hcoord] at hz
      have hzk : ((n : ℚ) + 1) * (z : ℚ) = (k : ℚ) := by
        field_simp at hz
        linarith
      exact_mod_cast hzk.symm
  · rintro ⟨m, rfl⟩ j
    refine ⟨m * ((n : ℤ) - j.val), ?_⟩
    simp only [typeAFundamentalWeightDual, SetLike.val_smul, Pi.smul_apply,
      typeAFundamentalWeight, zsmul_eq_mul]
    push_cast
    field_simp

/-- *The class of the first fundamental weight has additive order $`n + 1`.* -/
@[simp]
theorem addOrderOf_typeAFundamentalWeightClass :
    addOrderOf (typeAFundamentalWeightClass n) = n + 1 := by
  have hiff : ∀ k : ℤ,
      ((addOrderOf (typeAFundamentalWeightClass n) : ℤ) ∣ k) ↔ ((n : ℤ) + 1) ∣ k := by
    intro k
    rw [addOrderOf_dvd_iff_zsmul_eq_zero]
    exact zsmul_typeAFundamentalWeightClass_eq_zero_iff n k
  have h₁ : (addOrderOf (typeAFundamentalWeightClass n) : ℤ) ∣ ((n : ℤ) + 1) :=
    (hiff _).mpr dvd_rfl
  have h₂ : ((n : ℤ) + 1) ∣ (addOrderOf (typeAFundamentalWeightClass n) : ℤ) :=
    (hiff _).mp dvd_rfl
  have : (addOrderOf (typeAFundamentalWeightClass n) : ℤ) = (n : ℤ) + 1 :=
    Int.dvd_antisymm (Int.natCast_nonneg _) (by positivity) h₁ h₂
  exact_mod_cast this

/-- *The class of the first fundamental weight generates the discriminant group.* -/
theorem zmultiples_typeAFundamentalWeightClass :
    AddSubgroup.zmultiples (typeAFundamentalWeightClass n) = ⊤ := by
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, addOrderOf_typeAFundamentalWeightClass,
    natCard_discriminantGroup_typeARootLattice]

/-- *The discriminant group of the type $`A_n` root lattice is cyclic of order $`n + 1`*, with the
class of the first fundamental weight as the image of $`1`. -/
noncomputable def typeADiscriminantGroupEquiv :
    ZMod (n + 1) ≃+ (typeARootLattice n).DiscriminantGroup :=
  zmodAddEquivOfGenerator
    (fun x ↦ by rw [zmultiples_typeAFundamentalWeightClass]; exact AddSubgroup.mem_top x)
    (natCard_discriminantGroup_typeARootLattice n)

@[simp]
theorem typeADiscriminantGroupEquiv_apply_one :
    typeADiscriminantGroupEquiv n 1 = typeAFundamentalWeightClass n :=
  zmodAddEquivOfGenerator_apply_one _ _

/-- The label {lean}`a : ZMod (n + 1)` names the class $`\operatorname{val}(a) \cdot \omega_1`. -/
theorem typeADiscriminantGroupEquiv_apply (a : ZMod (n + 1)) :
    typeADiscriminantGroupEquiv n a = a.val • typeAFundamentalWeightClass n := by
  rw [← typeADiscriminantGroupEquiv_apply_one, ← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]

/-! ## The discriminant form on every class

The class of $`\omega_1` generates, so the two computations below give the discriminant form on the
whole of $`A_{A_n}` rather than only on the generator. -/

/-- *The discriminant quadratic value of the {lean}`k`-th multiple of the class of $`\omega_1` is
$`k^2 n / (2 (n + 1))`.* -/
@[simp]
theorem discriminantQuadraticMap_zsmul_typeAFundamentalWeightClass (k : ℤ) :
    (typeARootLattice n).discriminantQuadraticMap (isEven_typeARootLattice n)
        (k • typeAFundamentalWeightClass n) =
      ((((k : ℚ) * (k : ℚ) * (n : ℚ)) / (2 * ((n : ℚ) + 1)) : ℚ) : AddCircle (1 : ℚ)) := by
  have hgen :
    (typeARootLattice n).discriminantQuadraticMap (isEven_typeARootLattice n)
        (typeAFundamentalWeightClass n) =
      (((n : ℚ) / (2 * ((n : ℚ) + 1)) : ℚ) : AddCircle (1 : ℚ)) := by
    have hn : ((n : ℚ) + 1) ≠ 0 := natCast_add_one_ne_zero
    rw [typeAFundamentalWeightClass, discriminantQuadraticMap_mk]
    congr 1
    rw [coe_typeAFundamentalWeightDual, form_typeAFundamentalWeight_self]
    field_simp
  rw [QuadraticMap.map_smul, hgen, ← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- *The discriminant pairing of the {lean}`j`-th and {lean}`k`-th multiples of the class of
$`\omega_1` is $`j k n / (n + 1)`.* -/
-- This is not a simp lemma: its left-hand side reduces further by bilinearity and the generator
-- value, so the simp-normal-form linter rejects the attribute.
theorem discriminantPairing_zsmul_typeAFundamentalWeightClass (j k : ℤ) :
    (typeARootLattice n).discriminantPairing (j • typeAFundamentalWeightClass n)
        (k • typeAFundamentalWeightClass n) =
      ((((j : ℚ) * (k : ℚ) * (n : ℚ)) / ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := by
  have hgen :
    (typeARootLattice n).discriminantPairing (typeAFundamentalWeightClass n)
        (typeAFundamentalWeightClass n) =
      (((n : ℚ) / ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := by
    rw [typeAFundamentalWeightClass, discriminantPairing_mk,
      coe_typeAFundamentalWeightDual, form_typeAFundamentalWeight_self]
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, hgen,
    ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- *The discriminant quadratic value of the first fundamental weight is $`n / (2 (n + 1))`*, in
the half-norm convention. -/
@[simp]
theorem discriminantQuadraticMap_typeAFundamentalWeightClass :
    (typeARootLattice n).discriminantQuadraticMap (isEven_typeARootLattice n)
        (typeAFundamentalWeightClass n) =
      (((n : ℚ) / (2 * ((n : ℚ) + 1)) : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using discriminantQuadraticMap_zsmul_typeAFundamentalWeightClass n 1

/-- *The discriminant bilinear value of the first fundamental weight is $`n / (n + 1)`*, which is
twice the half-norm value, as the polar identity demands. -/
@[simp]
theorem discriminantPairing_typeAFundamentalWeightClass :
    (typeARootLattice n).discriminantPairing (typeAFundamentalWeightClass n)
        (typeAFundamentalWeightClass n) =
      (((n : ℚ) / ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using discriminantPairing_zsmul_typeAFundamentalWeightClass n 1 1

/-! ## The cyclic model of the discriminant quadratic module -/

/-- *The cyclic $`\mathbb{Z}/(n+1)` model of the type $`A_n` discriminant form*: the generator
carries the half-norm value $`n / (2 (n + 1))` of the first fundamental weight. -/
-- Exposing the body makes the model's carrier definitionally `ZMod (n + 1)`, as required by its
-- evaluation and isometry API; the analogous standard models for the other ADE rows do the same.
@[expose] noncomputable def typeAStandardQuadraticModule : FiniteQuadraticModule :=
  FiniteQuadraticModule.cyclic (n + 1) (((n : ℚ) / (2 * ((n : ℚ) + 1)) : ℚ) : AddCircle (1 : ℚ))
    (by
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      obtain ⟨c, hc⟩ := Int.even_mul_succ_self (n : ℤ)
      have hc' : (n : ℚ) * ((n : ℚ) + 1) = (c : ℚ) + (c : ℚ) := by exact_mod_cast hc
      refine AddCircle.zsmul_coe_eq_zero (c := c) ?_
      have key : ((((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) *
          ((n : ℚ) / (2 * ((n : ℚ) + 1))) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
        push_cast
        field_simp
      rw [key, hc']
      ring)
    (by
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      refine AddCircle.zsmul_coe_eq_zero (c := (n : ℤ)) ?_
      push_cast
      field_simp)

/-- The quadratic value on the reduction of any integer in the cyclic model. -/
@[simp]
theorem typeAStandardQuadraticModule_quadratic_intCast (k : ℤ) :
    (typeAStandardQuadraticModule n).quadratic (k : ZMod (n + 1)) =
      ((((k : ℚ) * (k : ℚ) * (n : ℚ)) / (2 * ((n : ℚ) + 1)) : ℚ) :
        AddCircle (1 : ℚ)) := by
  unfold typeAStandardQuadraticModule
  rw [FiniteQuadraticModule.cyclic_quadratic, FiniteQuadraticModule.cyclicMap_intCast,
    ← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- The pairing on the reductions of any two integers in the cyclic model. -/
@[simp]
theorem typeAStandardQuadraticModule_pairing_intCast (j k : ℤ) :
    (typeAStandardQuadraticModule n).toFiniteBilinearModule.pairing
        (j : ZMod (n + 1)) (k : ZMod (n + 1)) =
      ((((j : ℚ) * (k : ℚ) * (n : ℚ)) / ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := by
  have hn : ((n : ℚ) + 1) ≠ 0 := natCast_add_one_ne_zero
  unfold typeAStandardQuadraticModule
  rw [FiniteQuadraticModule.cyclic_pairing, FiniteQuadraticModule.polar_cyclicMap_intCast,
    ← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  field_simp

/-- The standard $`A_1` discriminant module is the binary standard quadratic alphabet, by the
identity on its carrier {lean}`ZMod 2`. Both use the half-norm convention $`q(a) = a^2 / 4`. -/
noncomputable def typeAOneZModStandardIsometry :
    FiniteQuadraticModule.Isometry (typeAStandardQuadraticModule 1)
      (FiniteQuadraticModule.zmodStandard 2 even_two) where
  toLinearEquiv := LinearEquiv.refl ℤ (ZMod 2)
  map_app' a := by
    -- Name the residue carrier explicitly before using its canonical integer representative.
    change ZMod 2 at a
    change (FiniteQuadraticModule.zmodStandard 2 even_two).quadratic a =
      (typeAStandardQuadraticModule 1).quadratic a
    have ha : (((a.val : ℤ) : ZMod 2)) = a := by
      exact_mod_cast ZMod.natCast_rightInverse a
    conv_lhs => rw [← ha]
    conv_rhs => rw [← ha]
    rw [FiniteQuadraticModule.zmodStandard_quadratic,
      FiniteQuadraticModule.zmodStandardMap_intCast,
      typeAStandardQuadraticModule_quadratic_intCast]
    congr 1
    norm_num [pow_two]

/-- The binary comparison preserves the residue label. -/
@[simp] theorem typeAOneZModStandardIsometry_apply (a : ZMod 2) :
    typeAOneZModStandardIsometry a = a := by rfl

/-- The inverse binary comparison preserves the residue label. -/
@[simp] theorem typeAOneZModStandardIsometry_symm_apply (a : ZMod 2) :
    typeAOneZModStandardIsometry.symm a = a := by rfl

/-- The additive equivalence underlying the binary comparison is the identity. -/
theorem typeAOneZModStandardIsometry_toAddEquiv :
    typeAOneZModStandardIsometry.toAddEquiv = AddEquiv.refl (ZMod 2) := by rfl

/-- In the standard $`A_1` discriminant alphabet, a residue has quadratic value one quarter of
its canonical representative. -/
theorem typeAStandardQuadraticModule_one_quadratic (a : ZMod 2) :
    (typeAStandardQuadraticModule 1).quadratic a =
      (((a.val : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← typeAOneZModStandardIsometry.map_app a,
    typeAOneZModStandardIsometry_apply, FiniteQuadraticModule.zmodStandard_quadratic,
    FiniteQuadraticModule.zmodStandardMap_val]
  have hlt : a.val < 2 := a.isLt
  interval_cases _ : a.val <;> norm_num

/-- In the standard $`A_2` discriminant module, the quadratic value of a symbol is $`0` at zero
and $`1/3` at either nonzero symbol. -/
@[simp]
theorem typeAStandardQuadraticModule_two_quadratic (a : ZMod 3) :
    (typeAStandardQuadraticModule 2).quadratic a =
      (((if a ≠ 0 then 1 else 0 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  have ha : (((a.val : ℤ) : ZMod 3)) = a := by
    exact_mod_cast ZMod.natCast_rightInverse a
  conv_lhs => rw [← ha]
  rw [typeAStandardQuadraticModule_quadratic_intCast]
  have ha_le : a.val < 3 := a.isLt
  interval_cases hval : a.val
  · rw [← ha]
    simp
  · have ha0 : a ≠ 0 := by
      intro ha0
      rw [ha0] at hval
      norm_num at hval
    rw [ite_eq_left ha0]
    norm_num
  · have ha0 : a ≠ 0 := by
      intro ha0
      rw [ha0] at hval
      norm_num at hval
    rw [ite_eq_left ha0]
    norm_num only [Nat.cast_ofNat]
    rw [show (4 / 3 : ℚ) = 1 + 1 / 3 by norm_num, AddCircle.coe_add]
    norm_num

/-- The polar pairing of arbitrary symbols in the $`A_2` discriminant form is $`2ab/3`, using
their canonical representatives in $`\{0, 1, 2\}`. -/
@[simp]
theorem typeAStandardQuadraticModule_two_pairing (a b : ZMod 3) :
    (typeAStandardQuadraticModule 2).toFiniteBilinearModule.pairing a b =
      (((2 * (a.val : ℚ) * (b.val : ℚ)) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  have ha : (((a.val : ℤ) : ZMod 3)) = a := by
    exact_mod_cast ZMod.natCast_rightInverse a
  have hb : (((b.val : ℤ) : ZMod 3)) = b := by
    exact_mod_cast ZMod.natCast_rightInverse b
  conv_lhs => rw [← ha, ← hb]
  rw [typeAStandardQuadraticModule_pairing_intCast]
  norm_num
  ring_nf

/-- The generator of the cyclic model has quadratic value $`n / (2 (n + 1))`. -/
@[simp]
theorem typeAStandardQuadraticModule_quadratic_one :
    (typeAStandardQuadraticModule n).quadratic (1 : ZMod (n + 1)) =
      (((n : ℚ) / (2 * ((n : ℚ) + 1)) : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using typeAStandardQuadraticModule_quadratic_intCast n 1

/-- The generator of the cyclic model has self-pairing $`n / (n + 1)`. -/
@[simp]
theorem typeAStandardQuadraticModule_pairing_one_one :
    (typeAStandardQuadraticModule n).toFiniteBilinearModule.pairing
        (1 : ZMod (n + 1)) (1 : ZMod (n + 1)) =
      (((n : ℚ) / ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using typeAStandardQuadraticModule_pairing_intCast n 1 1

/-- *The cyclic model is isometric to the discriminant quadratic module of the type $`A_n` root
lattice*, by the identification carrying $`1` to the class of the first fundamental weight.

This is the $`A_n` row of the ADE table: not only is the discriminant group cyclic of order
$`n + 1`, its quadratic form is the displayed one. A single generator value suffices, because an
additive equivalence out of a cyclic group is determined by the image of its generator. -/
noncomputable def typeADiscriminantQuadraticIsometry :
    FiniteQuadraticModule.Isometry (typeAStandardQuadraticModule n)
      ((typeARootLattice n).discriminantQuadraticModule (isEven_typeARootLattice n)) :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator (n + 1)
    (FiniteQuadraticModule.cyclicMap (n + 1) _ _ _)
    ((typeARootLattice n).discriminantQuadraticMap (isEven_typeARootLattice n))
    (typeADiscriminantGroupEquiv n)
    (by
      rw [typeADiscriminantGroupEquiv_apply_one,
        discriminantQuadraticMap_typeAFundamentalWeightClass,
        FiniteQuadraticModule.cyclicMap_one])

/-- The underlying additive equivalence of the type-$`A_n` quadratic isometry. -/
@[simp]
theorem typeADiscriminantQuadraticIsometry_toAddEquiv :
    (typeADiscriminantQuadraticIsometry n).toAddEquiv = typeADiscriminantGroupEquiv n :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_toAddEquiv (n + 1) _ _ _ _

/-- The type-$`A_n` quadratic isometry acts through the discriminant-group equivalence. -/
@[simp]
theorem typeADiscriminantQuadraticIsometry_apply (x : ZMod (n + 1)) :
    typeADiscriminantQuadraticIsometry n x = typeADiscriminantGroupEquiv n x :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_apply (n + 1) _ _ _ _ x

/-- The type-$`A_n` quadratic isometry carries the generator of $`\mathbb{Z}/(n+1)` to the class of
the first fundamental weight. -/
theorem typeADiscriminantQuadraticIsometry_one :
    typeADiscriminantQuadraticIsometry n (1 : ZMod (n + 1)) = typeAFundamentalWeightClass n := by
  rw [typeADiscriminantQuadraticIsometry_apply, typeADiscriminantGroupEquiv_apply_one]

/-- *The cyclic $`\mathbb{Z}/(n+1)` model is nondegenerate.* -/
theorem isNondegenerate_typeAStandardQuadraticModule :
    (typeAStandardQuadraticModule n).IsNondegenerate :=
  ((typeADiscriminantQuadraticIsometry n).isNondegenerate_iff).mpr
    (isNondegenerate_discriminantQuadraticModule _ _)

end IntegralLattice

end TauCeti
