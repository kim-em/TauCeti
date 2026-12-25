/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RingTheory.MvPolynomial.Block.Dehomogenize
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.RingTheory.MvPolynomial.Box
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic coefficient modules $`L_{n,s}` and the weight-$`(n, s)` slash

Let $`K` be a commutative semiring, $`\iota` a finite set, $`n : \iota \to \mathbb{N}` and
$`s : \iota \to \mathbb{Z}`. The algebraic coefficient module $`L_n(K)` is the $`K`-module of
polynomials in variables $`z_i`, $`i : \iota`, of degree at most $`n(i)` in $`z_i`, that is
{name}`MvPolynomial.restrictSupport` on the box of exponents bounded by $`n`
({forward}`TauCeti.algWeightModule`). A tuple $`\gamma = (\gamma_i)` of invertible $`2 \times 2`
matrices $`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}` acts on it by the
weight-$`(n, s)` slash

$`P \mid \gamma = \prod_i \det(\gamma_i)^{s_i} (c_i z_i + d_i)^{n_i} \cdot P((a_i z_i + b_i) / (c_i z_i + d_i))`,

that is,
$`z^m \mapsto \prod_i \det(\gamma_i)^{s_i} (a_i z_i + b_i)^{m_i} (c_i z_i + d_i)^{n_i - m_i}` on
monomials ({forward}`TauCeti.coe_algWeightSlash_monomial`). These modules, with the action of
$`\operatorname{GL}_2` of a completion of a number field through its embeddings, are the
coefficients of the classical forms on a definite quaternion algebra; the weights $`k_i = n_i + 2`
and the determinant twists $`s_i` are their algebraic weight.

The slash is a right action, $`P \mid (\gamma \delta) = (P \mid \gamma) \mid \delta`
({forward}`TauCeti.algWeightSlash_mul_apply`). The proof passes through the homogeneous model:
writing $`z_i^{m_i}` as $`X_i^{m_i} Y_i^{n_i - m_i}` identifies $`L_n(K)` with the polynomials in
$`Y_i = X (i, 0)` and $`X_i = X (i, 1)` that are homogeneous of degree $`n_i` in each pair
({name}`MvPolynomial.blockDehomogenizeEquiv`), and there the untwisted slash is the linear
substitution $`X_i \mapsto a_i X_i + b_i Y_i`, $`Y_i \mapsto c_i X_i + d_i Y_i` of
{name}`MvPolynomial.linearSubst`, which is a right action of the matrix monoid. In one variable the
homogeneous model is the module of binary forms of
{name (scope := "TauCeti.NumberTheory.ModularForms.BinaryForms")}`TauCeti.binaryFormRep`.

The untwisted slash {forward}`TauCeti.algWeightMatrixRep` is defined for every tuple of matrices,
invertible or not, and so is a right action of the multiplicative monoid
{forward_lean}`ι → Matrix (Fin 2) (Fin 2) K`; the twist by $`\prod_i \det(\gamma_i)^{s_i}`, for
integers $`s_i` of either sign, needs a commutative ring $`K` and invertible matrices, and gives the
right action {forward}`TauCeti.algWeightAction` of $`\iota \to \operatorname{GL}_2(K)`.

## Main definitions

* {forward}`TauCeti.algWeightModule` applied to $`K` and $`n`: the polynomials of degree at most
  $`n(i)` in each $`z_i`.
* {forward_lean (ns := TauCeti)}`algWeightSubstMatrix γ`: the block-diagonal matrix of the
  substitution $`X_i \mapsto a_i X_i + b_i Y_i`, $`Y_i \mapsto c_i X_i + d_i Y_i` in the homogeneous
  coordinates.
* {forward}`TauCeti.algWeightHomogeneousRep` applied to $`K` and $`n`: the same substitution on the
  homogeneous model.
* {forward}`TauCeti.algWeightMatrixRep` applied to $`K` and $`n`: the untwisted slash, a
  representation of the opposite of the monoid {forward_lean}`ι → Matrix (Fin 2) (Fin 2) K`.
* {forward}`TauCeti.algWeightDetChar` applied to $`K` and $`s`: the character
  $`\gamma \mapsto \prod_i \det(\gamma_i)^{s_i}`.
* {forward}`TauCeti.algWeightAction` applied to $`K`, $`n` and $`s`: the weight-$`(n, s)` slash, a
  representation of the opposite of $`\iota \to \operatorname{GL}_2(K)`.
* {forward_lean (ns := TauCeti)}`algWeightSlash n s γ`: the linear map $`P \mapsto P \mid \gamma`.

## Main results

* {forward}`TauCeti.coe_algWeightMatrixRep_monomial`: the untwisted slash of a monomial.
* {forward}`TauCeti.algWeightMatrixRep_scalar`: the scalar tuple $`(u_i I)` acts by
  $`\prod_i u_i^{n_i}` in the untwisted slash.
* {forward}`TauCeti.algWeightSlash_one`, {forward}`TauCeti.algWeightSlash_mul`,
  {forward}`TauCeti.algWeightSlash_mul_apply`: the slash is a right action.
* {forward}`TauCeti.coe_algWeightSlash_monomial`: the slash of a monomial.
* {forward}`TauCeti.algWeightSlash_scalar`: the scalar tuple $`(u_i I)` acts by
  $`\prod_i u_i^{n_i + 2 s_i}`.
* {forward}`TauCeti.finrank_algWeightModule`: $`L_n(K)` has rank $`\prod_i (n_i + 1)`.
* {forward}`TauCeti.mapRestrictSupport_algWeightSlash`: changing coefficients along a ring map
  carries the slash by $`\gamma` to the slash by the image of $`\gamma`.

## References

* K. Buzzard, _On $`p`-adic families of automorphic forms_, in *Modular curves and abelian
  varieties*, Progr. Math. 224, Birkhäuser (2004), §§2 and 7.
* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320, Cambridge University Press (2007), §§9–10.
-/

public section

open MvPolynomial Matrix MulOpposite

namespace TauCeti

variable {ι K : Type*}

section Semiring

variable [CommSemiring K]

section Module

variable (K) in
/-- The algebraic coefficient module $`L_n(K)`: the polynomials in the variables $`z_i`,
$`i : \iota`, of degree at most $`n(i)` in each $`z_i`. Its monomial basis is
{lean}`MvPolynomial.basisRestrictSupport K {m | ∀ i, m i ≤ n i}`. -/
noncomputable abbrev algWeightModule (n : ι → ℕ) : Submodule K (MvPolynomial ι K) :=
  restrictSupport K {m : ι →₀ ℕ | ∀ i, m i ≤ n i}

/-- A polynomial lies in $`L_n(K)` when each of its monomials has degree at most $`n(i)` in $`z_i`.
-/
theorem mem_algWeightModule {n : ι → ℕ} {P : MvPolynomial ι K} :
    P ∈ algWeightModule K n ↔ ∀ m ∈ P.support, ∀ i, m i ≤ n i := by
  simp only [algWeightModule, mem_restrictSupport_iff, Set.subset_def, Finset.mem_coe,
    Set.mem_ofPred_eq]

/-- A polynomial lies in $`L_n(K)` exactly when its degree in each $`z_i` is at most $`n(i)`. -/
theorem mem_algWeightModule_iff_degreeOf_le {n : ι → ℕ} {P : MvPolynomial ι K} :
    P ∈ algWeightModule K n ↔ ∀ i, P.degreeOf i ≤ n i :=
  mem_restrictSupport_iff_degreeOf_le

/-- A monomial $`r z^m` lies in $`L_n(K)` when $`m i \le n i` for every $`i`, or $`r = 0`. -/
theorem monomial_mem_algWeightModule {n : ι → ℕ} {m : ι →₀ ℕ} {r : K} :
    monomial m r ∈ algWeightModule K n ↔ (∀ i, m i ≤ n i) ∨ r = 0 :=
  monomial_mem_restrictSupport K

/-- The algebraic coefficient module $`L_n(K)` has rank $`\prod_i (n_i + 1)`; its monomial basis is
{name}`MvPolynomial.basisRestrictSupport`. -/
theorem finrank_algWeightModule [Fintype ι] [StrongRankCondition K] (n : ι → ℕ) :
    Module.finrank K (algWeightModule K n) = ∏ i, (n i + 1) :=
  finrank_restrictSupport_box K n

end Module

variable [DecidableEq ι]

section Matrix

/-- The matrix of the substitution $`X_i \mapsto a_i X_i + b_i Y_i`,
$`Y_i \mapsto c_i X_i + d_i Y_i` in the variables $`Y_i = X (i, 0)` and $`X_i = X (i, 1)`, for
$`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}`. It is block diagonal, and its
block at $`i` is $`\gamma_i` with rows and columns reindexed by {name}`Fin.rev`, because the affine
variable $`X_i` is the second coordinate of the pair. -/
def algWeightSubstMatrix (γ : ι → Matrix (Fin 2) (Fin 2) K) :
    Matrix (ι × Fin 2) (ι × Fin 2) K :=
  (blockDiagonal fun i ↦ (γ i).submatrix Fin.rev Fin.rev).submatrix
    (Equiv.prodComm ι (Fin 2)) (Equiv.prodComm ι (Fin 2))

theorem algWeightSubstMatrix_apply (γ : ι → Matrix (Fin 2) (Fin 2) K) (x y : ι × Fin 2) :
    algWeightSubstMatrix γ x y = if x.1 = y.1 then γ x.1 x.2.rev y.2.rev else 0 := by
  obtain ⟨i, p⟩ := x
  obtain ⟨j, q⟩ := y
  by_cases h : i = j
  · subst h
    simp [algWeightSubstMatrix]
  · simp [algWeightSubstMatrix, blockDiagonal_apply', h]

/-- Changing coefficients commutes with forming {name}`TauCeti.algWeightSubstMatrix`. -/
theorem algWeightSubstMatrix_map {L : Type*} [CommSemiring L] (f : K →+* L)
    (γ : ι → Matrix (Fin 2) (Fin 2) K) :
    (algWeightSubstMatrix γ).map f = algWeightSubstMatrix fun i ↦ (γ i).map f := by
  ext x y
  simp only [Matrix.map_apply, algWeightSubstMatrix_apply]
  split_ifs <;> simp

@[simp]
theorem algWeightSubstMatrix_one : algWeightSubstMatrix (1 : ι → Matrix (Fin 2) (Fin 2) K) = 1 := by
  have h : (fun i ↦ (1 : ι → Matrix (Fin 2) (Fin 2) K) i |>.submatrix Fin.rev Fin.rev) = 1 :=
    funext fun _ ↦ submatrix_one_equiv Fin.revPerm
  rw [algWeightSubstMatrix, h, blockDiagonal_one, submatrix_one_equiv]

variable [Fintype ι]

@[simp]
theorem algWeightSubstMatrix_mul (γ δ : ι → Matrix (Fin 2) (Fin 2) K) :
    algWeightSubstMatrix (γ * δ) = algWeightSubstMatrix γ * algWeightSubstMatrix δ := by
  rw [algWeightSubstMatrix, algWeightSubstMatrix, algWeightSubstMatrix, submatrix_mul_equiv,
    ← blockDiagonal_mul]
  congr 2
  funext i
  exact (submatrix_mul_equiv (γ i) (δ i) Fin.rev Fin.revPerm Fin.rev).symm

/-- The substitution of {lean}`TauCeti.algWeightSubstMatrix γ` is the substitution of the
block-linear forms whose block at $`i` is $`\gamma_i` with rows and columns reindexed by
{name}`Fin.rev`. -/
theorem linearSubst_algWeightSubstMatrix (γ : ι → Matrix (Fin 2) (Fin 2) K) :
    linearSubst (algWeightSubstMatrix γ) = aeval (blockLinearForm fun i p q ↦ γ i p.rev q.rev) := by
  rw [linearSubst_eq_aeval_blockLinearForm_of_block fun x y h ↦ by
    simp [algWeightSubstMatrix_apply, h]]
  simp [algWeightSubstMatrix_apply]

/-- The substitution of {lean}`TauCeti.algWeightSubstMatrix γ` sends the affine variable $`X_i` to
$`a_i X_i + b_i Y_i`. -/
theorem linearSubst_algWeightSubstMatrix_X_one (γ : ι → Matrix (Fin 2) (Fin 2) K) (i : ι) :
    linearSubst (algWeightSubstMatrix γ) (X (i, 1)) =
      C (γ i 0 0) * X (i, 1) + C (γ i 0 1) * X (i, 0) := by
  rw [linearSubst_algWeightSubstMatrix, aeval_X, blockLinearForm_apply, Fin.sum_univ_two, add_comm]
  simp

/-- The substitution of {lean}`TauCeti.algWeightSubstMatrix γ` sends the homogenizing variable
$`Y_i` to $`c_i X_i + d_i Y_i`. -/
theorem linearSubst_algWeightSubstMatrix_X_zero (γ : ι → Matrix (Fin 2) (Fin 2) K) (i : ι) :
    linearSubst (algWeightSubstMatrix γ) (X (i, 0)) =
      C (γ i 1 0) * X (i, 1) + C (γ i 1 1) * X (i, 0) := by
  rw [linearSubst_algWeightSubstMatrix, aeval_X, blockLinearForm_apply, Fin.sum_univ_two, add_comm]
  simp

/-- The block-diagonal substitution preserves multihomogeneity in the pairs $`(Y_i, X_i)`. -/
theorem _root_.MvPolynomial.IsMultiHomogeneous.linearSubst_algWeightSubstMatrix {n : ι → ℕ}
    {P : MvPolynomial (ι × Fin 2) K} (hP : IsMultiHomogeneous n P)
    (γ : ι → Matrix (Fin 2) (Fin 2) K) :
    IsMultiHomogeneous n (linearSubst (algWeightSubstMatrix γ) P) :=
  hP.linearSubst_of_block fun x y h ↦ by simp [algWeightSubstMatrix_apply, h]

end Matrix

variable [Fintype ι]

section Rep

variable (K) in
/-- The untwisted slash in the homogeneous model: the right action of tuples of $`2 \times 2`
matrices on the polynomials that are homogeneous of degree $`n(i)` in each pair $`(Y_i, X_i)`, by
the substitution $`X_i \mapsto a_i X_i + b_i Y_i`, $`Y_i \mapsto c_i X_i + d_i Y_i`. -/
noncomputable def algWeightHomogeneousRep (n : ι → ℕ) :
    Representation K (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ (multiHomogeneousSubmodule K (Fin 2) n)
    where
  toFun γ := (linearSubst (algWeightSubstMatrix γ.unop)).toLinearMap.restrict fun _ hP ↦
    mem_multiHomogeneousSubmodule.2
      ((mem_multiHomogeneousSubmodule.1 hP).linearSubst_algWeightSubstMatrix _)
  map_one' := LinearMap.ext fun P ↦ Subtype.ext <| by simp [linearSubst_one]
  map_mul' γ δ := LinearMap.ext fun P ↦ Subtype.ext <| by
    simp [algWeightSubstMatrix_mul, linearSubst_mul_apply]

@[simp]
theorem coe_algWeightHomogeneousRep_apply {n : ι → ℕ} (γ : (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ)
    (P : multiHomogeneousSubmodule K (Fin 2) n) :
    (algWeightHomogeneousRep K n γ P : MvPolynomial (ι × Fin 2) K) =
      linearSubst (algWeightSubstMatrix γ.unop) P :=
  (rfl)

variable (K) in
/-- *The untwisted slash.* The right action of the monoid of tuples of $`2 \times 2` matrices
$`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}` on $`L_n(K)`,
$`P \mapsto \prod_i (c_i z_i + d_i)^{n_i} \cdot P((a_i z_i + b_i) / (c_i z_i + d_i))`: the
homogeneous substitution {name}`TauCeti.algWeightHomogeneousRep`, transported along
dehomogenization. -/
noncomputable def algWeightMatrixRep (n : ι → ℕ) :
    Representation K (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ (algWeightModule K n) :=
  (blockDehomogenizeEquiv K n).conjRingEquiv.toMonoidHom.comp (algWeightHomogeneousRep K n)

/-- The untwisted slash of {lean}`P` dehomogenizes the substitution into the block homogenization
of {lean}`P`. -/
theorem coe_algWeightMatrixRep_apply {n : ι → ℕ} (γ : (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ)
    (P : algWeightModule K n) :
    (algWeightMatrixRep K n γ P : MvPolynomial ι K) =
      blockDehomogenize (linearSubst (algWeightSubstMatrix γ.unop)
        (rename (Sum.elim (·, (0 : Fin 2)) (·, 1)) (blockHomogenize id n (P : MvPolynomial ι K))))
    := by
  simp [algWeightMatrixRep]

/-- *The untwisted slash of a monomial.* For $`m \le n`, the slash of $`z^m` by
$`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}` is
$`\prod_i (a_i z_i + b_i)^{m_i} (c_i z_i + d_i)^{n_i - m_i}`. -/
theorem coe_algWeightMatrixRep_monomial {n : ι → ℕ} (γ : (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ)
    {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ n i) :
    (algWeightMatrixRep K n γ ⟨monomial m 1, by simp [hm]⟩ : MvPolynomial ι K) =
      ∏ i, (C (γ.unop i 0 0) * X i + C (γ.unop i 0 1)) ^ m i *
        (C (γ.unop i 1 0) * X i + C (γ.unop i 1 1)) ^ (n i - m i) := by
  rw [coe_algWeightMatrixRep_apply, ← coe_blockDehomogenizeEquiv_symm_apply,
    coe_blockDehomogenizeEquiv_symm_monomial hm]
  simp only [map_prod, map_mul, map_pow, linearSubst_algWeightSubstMatrix_X_one,
    linearSubst_algWeightSubstMatrix_X_zero, map_add, algHom_C, algebraMap_eq,
    blockDehomogenize_X_one, blockDehomogenize_X_zero, mul_one]

/-- The scalar matrix $`u \cdot 1` in every factor acts on $`L_n(K)` by $`\prod_i u_i^{n_i}` in the
untwisted slash. -/
theorem algWeightMatrixRep_scalar {n : ι → ℕ} (u : ι → K) :
    algWeightMatrixRep K n (op fun i ↦ Matrix.scalar (Fin 2) (u i)) =
      (∏ i, u i ^ n i) • LinearMap.id := by
  refine (basisRestrictSupport K _).ext fun m ↦ Subtype.ext ?_
  have hm : ∀ i, (m : ι →₀ ℕ) i ≤ n i := m.property
  have key (i : ι) :
      (C (u i) * X i) ^ (m : ι →₀ ℕ) i * C (u i) ^ (n i - (m : ι →₀ ℕ) i) =
        C (u i) ^ n i * X i ^ (m : ι →₀ ℕ) i := by
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hm i)]
  rw [basisRestrictSupport_apply, coe_algWeightMatrixRep_monomial _ hm]
  simp [smul_eq_C_mul, monomial_eq, Finsupp.prod_pow, key, Finset.prod_mul_distrib]

end Rep

end Semiring

section Twist

variable [CommRing K] [Fintype ι] [DecidableEq ι]

variable (K) in
/-- The character $`\gamma \mapsto \prod_i \det(\gamma_i)^{s_i}` of the opposite of
{lean}`ι → GL (Fin 2) K`, by which the weight-$`(n, s)` slash twists the untwisted one. -/
def algWeightDetChar (s : ι → ℤ) : (ι → GL (Fin 2) K)ᵐᵒᵖ →* Kˣ where
  toFun γ := ∏ i, GeneralLinearGroup.det (γ.unop i) ^ s i
  map_one' := by simp
  map_mul' γ δ := by
    simp [mul_zpow, Finset.prod_mul_distrib, mul_comm]

omit [DecidableEq ι] in
@[simp]
theorem algWeightDetChar_apply (s : ι → ℤ) (γ : (ι → GL (Fin 2) K)ᵐᵒᵖ) :
    algWeightDetChar K s γ = ∏ i, GeneralLinearGroup.det (γ.unop i) ^ s i :=
  (rfl)

variable (K) in
/-- *The weight-$`(n, s)` slash* as a right action of {lean}`ι → GL (Fin 2) K` on $`L_n(K)`: the
untwisted slash {name}`TauCeti.algWeightMatrixRep` of the underlying matrices, twisted by the
character $`\gamma \mapsto \prod_i \det(\gamma_i)^{s_i}`. -/
noncomputable def algWeightAction (n : ι → ℕ) (s : ι → ℤ) :
    Representation K (ι → GL (Fin 2) K)ᵐᵒᵖ (algWeightModule K n) :=
  Representation.charTwist (algWeightDetChar K s)
    ((algWeightMatrixRep K n).comp (MonoidHom.op (MonoidHom.compLeft (Units.coeHom _) ι)))

/-- The weight-$`(n, s)` slash $`P \mapsto P \mid \gamma` of $`\gamma = (\gamma_i)` in
{lean}`ι → GL (Fin 2) K` on $`L_n(K)`,
$`P \mid \gamma = \prod_i \det(\gamma_i)^{s_i} (c_i z_i + d_i)^{n_i} \cdot P((a_i z_i + b_i) / (c_i z_i + d_i))`.
-/
noncomputable def algWeightSlash (n : ι → ℕ) (s : ι → ℤ) (γ : ι → GL (Fin 2) K) :
    algWeightModule K n →ₗ[K] algWeightModule K n :=
  algWeightAction K n s (op γ)

@[simp]
theorem algWeightAction_op (n : ι → ℕ) (s : ι → ℤ) (γ : ι → GL (Fin 2) K) :
    algWeightAction K n s (op γ) = algWeightSlash n s γ :=
  (rfl)

/-- The weight-$`(n, s)` slash is the untwisted slash of the underlying matrices, multiplied by
$`\prod_i \det(\gamma_i)^{s_i}`. -/
theorem algWeightSlash_eq_smul (n : ι → ℕ) (s : ι → ℤ) (γ : ι → GL (Fin 2) K) :
    algWeightSlash n s γ =
      ((∏ i, GeneralLinearGroup.det (γ i) ^ s i : Kˣ) : K) •
        algWeightMatrixRep K n (op fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) K)) := by
  have hγ : MonoidHom.compLeft (Units.coeHom (Matrix (Fin 2) (Fin 2) K)) ι γ =
      fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) K) :=
    funext (MonoidHom.compLeft_apply _ _ γ)
  simp only [algWeightSlash, algWeightAction, Representation.charTwist_apply,
    MonoidHom.comp_apply, MonoidHom.op_apply_apply, Function.comp_apply, algWeightDetChar_apply,
    unop_op, hγ]

@[simp]
theorem algWeightSlash_one (n : ι → ℕ) (s : ι → ℤ) :
    algWeightSlash n s (1 : ι → GL (Fin 2) K) = LinearMap.id :=
  map_one (algWeightAction K n s)

/-- The weight-$`(n, s)` slash is a right action: the slash by $`\gamma \delta` is the slash by
{lean}`γ` followed by the slash by {lean}`δ`. -/
theorem algWeightSlash_mul (n : ι → ℕ) (s : ι → ℤ) (γ δ : ι → GL (Fin 2) K) :
    algWeightSlash n s (γ * δ) = algWeightSlash n s δ ∘ₗ algWeightSlash n s γ :=
  map_mul (algWeightAction K n s) (op δ) (op γ)

/-- $`P \mid (\gamma \delta) = (P \mid \gamma) \mid \delta`. -/
theorem algWeightSlash_mul_apply (n : ι → ℕ) (s : ι → ℤ) (γ δ : ι → GL (Fin 2) K)
    (P : algWeightModule K n) :
    algWeightSlash n s (γ * δ) P = algWeightSlash n s δ (algWeightSlash n s γ P) := by
  rw [algWeightSlash_mul, LinearMap.comp_apply]

/-- *The weight-$`(n, s)` slash of a monomial.* For $`m \le n` and
$`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}`,
$`z^m \mid \gamma = \prod_i \det(\gamma_i)^{s_i} \cdot \prod_i (a_i z_i + b_i)^{m_i} (c_i z_i + d_i)^{n_i - m_i}`.
-/
theorem coe_algWeightSlash_monomial (n : ι → ℕ) (s : ι → ℤ) (γ : ι → GL (Fin 2) K)
    {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ n i) :
    (algWeightSlash n s γ ⟨monomial m 1, by simp [hm]⟩ : MvPolynomial ι K) =
      ((∏ i, GeneralLinearGroup.det (γ i) ^ s i : Kˣ) : K) •
        ∏ i, (C (γ i 0 0) * X i + C (γ i 0 1)) ^ m i *
          (C (γ i 1 0) * X i + C (γ i 1 1)) ^ (n i - m i) := by
  rw [algWeightSlash_eq_smul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_algWeightMatrixRep_monomial _ hm, unop_op]

/-- *Scalars.* The scalar tuple $`(u_i \cdot 1)` acts on $`L_n(K)` by $`\prod_i u_i^{n_i + 2 s_i}`.
-/
theorem algWeightSlash_scalar (n : ι → ℕ) (s : ι → ℤ) (u : ι → Kˣ) :
    algWeightSlash n s (fun i ↦ GeneralLinearGroup.scalar (Fin 2) (u i)) =
      ((∏ i, u i ^ ((n i : ℤ) + 2 * s i) : Kˣ) : K) • LinearMap.id := by
  rw [algWeightSlash_eq_smul]
  simp only [GeneralLinearGroup.coe_scalar]
  rw [algWeightMatrixRep_scalar, smul_smul]
  congr 1
  have key (i : ι) : (u i ^ 2) ^ s i * u i ^ n i = u i ^ ((n i : ℤ) + 2 * s i) := by
    rw [zpow_add, zpow_mul, zpow_natCast, mul_comm]
    norm_cast
  simp only [GeneralLinearGroup.det_scalar, Fintype.card_fin, ← key, Finset.prod_mul_distrib,
    Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]

omit [DecidableEq ι] in
/-- Changing coefficients along a ring map {lean}`f` carries the determinant character at {lean}`γ`
to the determinant character at the image of {lean}`γ`. -/
theorem algWeightDetChar_map {L : Type*} [CommRing L] (f : K →+* L) (s : ι → ℤ)
    (γ : ι → GL (Fin 2) K) :
    algWeightDetChar L s (op fun i ↦ GeneralLinearGroup.map f (γ i)) =
      Units.map (f : K →* L) (algWeightDetChar K s (op γ)) := by
  simp [GeneralLinearGroup.map_det, map_prod, map_zpow]

/-- *Change of coefficients.* For a ring map {lean}`f : K →+* L`, changing the coefficients of
$`P \mid \gamma` along {lean}`f` gives the slash, by the image of {lean}`γ`, of {lean}`P` with
coefficients changed. -/
theorem mapRestrictSupport_algWeightSlash {L : Type*} [CommRing L] (f : K →+* L) (n : ι → ℕ)
    (s : ι → ℤ) (γ : ι → GL (Fin 2) K) (P : algWeightModule K n) :
    mapRestrictSupport _ f (algWeightSlash n s γ P) =
      algWeightSlash n s (fun i ↦ GeneralLinearGroup.map f (γ i)) (mapRestrictSupport _ f P) := by
  refine Subtype.ext ?_
  have hdet := congrArg Units.val (algWeightDetChar_map f s γ)
  simp only [algWeightDetChar_apply, unop_op, Units.coe_map, MonoidHom.coe_ofClass] at hdet
  simp [algWeightSlash_eq_smul, coe_algWeightMatrixRep_apply, smul_eq_C_mul, map_linearSubst,
    map_blockDehomogenize, map_rename, ← blockHomogenize_map, algWeightSubstMatrix_map, hdet]

end Twist

/-! ### The right-action convention

In one variable with $`n = 1`, take {forward_lean}`γ = !![1, 1; 0, 1]` and
{forward_lean}`δ = !![1, 0; 1, 1]`. The slash of $`\gamma` fixes the constant $`1` and the slash of
$`\delta` sends it to $`z + 1`, so the right action gives
$`1 \mid (\gamma \delta) = (1 \mid \gamma) \mid \delta = z + 1` with
{forward_lean}`γ * δ = !![2, 1; 1, 1]`, while the other product
{forward_lean}`δ * γ = !![1, 1; 1, 2]` sends $`1` to $`z + 2`. -/

example : (algWeightMatrixRep ℤ (fun _ : Fin 1 ↦ 1) (op fun _ ↦ !![2, 1; 1, 1])
    ⟨monomial 0 1, by simp [mem_restrictSupport_iff]⟩ :
      MvPolynomial (Fin 1) ℤ) = X 0 + 1 := by
  rw [coe_algWeightMatrixRep_monomial _ (by simp)]
  simp

example : (algWeightMatrixRep ℤ (fun _ : Fin 1 ↦ 1) (op fun _ ↦ !![1, 1; 1, 2])
    ⟨monomial 0 1, by simp [mem_restrictSupport_iff]⟩ :
      MvPolynomial (Fin 1) ℤ) = X 0 + 2 := by
  rw [coe_algWeightMatrixRep_monomial _ (by simp)]
  simp

end TauCeti
