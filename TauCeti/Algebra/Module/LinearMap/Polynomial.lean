/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Determinant.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant polynomial of a linear family of endomorphisms

Let $`L` and $`M` be modules over a commutative ring $`R`, with $`M` finite free, let a linear map
$`\varphi` from $`L` to $`\operatorname{End}_R(M)` be a linear family of endomorphisms, and let $`b`
be a basis of $`L` indexed by a finite type $`\iota`. The *determinant polynomial*
$`\operatorname{detPoly}(\varphi, b)` is the determinant of the generic element
$`\sum_i X_i \cdot \varphi(b_i)` of the family: a polynomial in the coordinates $`X_i`, which
evaluates at the coordinates of any $`x : L` to $`\det(\varphi(x))`.

For an order $`O` acting on a module $`M` this is the polynomial $`\operatorname{Det}_{O|M}` of
Kottwitz and Lan, whose equality with a fixed reference polynomial is the determinant condition on
the Lie algebra of an abelian scheme with $`O`-action. Unlike the trace
$`x \mapsto \operatorname{tr}(\varphi(x))`, it distinguishes modules in positive characteristic:
over a field of characteristic $`p`, the module $`M^p` has trace map $`0`, like the zero module, but
determinant polynomial that of $`M` raised to the power $`p`.

It is defined as $`(-1)^{\operatorname{finrank}(R, M)}` times the constant coefficient of Mathlib's
generic characteristic polynomial $`\operatorname{polyCharpoly}(\varphi, b)`, and characterized by
the following facts.

## Main results

* {forward}`LinearMap.eval_detPoly`: $`\operatorname{detPoly}(\varphi, b)` evaluates at the
  coordinates of $`x : L` to $`\det(\varphi(x))`.
* {forward}`LinearMap.aeval_detPoly`: in any commutative $`R`-algebra $`A`,
  $`\operatorname{detPoly}(\varphi, b)` evaluates at $`c : \iota \to A` to the determinant of
  $`\sum_i c_i \cdot \varphi(b_i)` on $`A \otimes_{R} M`;
  {forward}`LinearMap.detPoly_eq_det_sum_X_smul` is the case of the generic point over
  $`\operatorname{MvPolynomial}(\iota, R)`.
* {forward}`LinearMap.aeval_detPoly_eq_charpoly`: when some $`u : L` acts as the identity,
  $`\operatorname{detPoly}(\varphi, b)` determines the characteristic polynomial of every
  $`\varphi x`, as its value at the coordinates of $`X \cdot u - x`.
* {forward}`LinearMap.detPoly_baseChange`: the determinant polynomial commutes with base change.
* {forward}`LinearMap.aeval_toMvPolynomial_detPoly`: a change of basis of $`L` substitutes the
  coordinates of the new generic element, as for {name}`LinearMap.polyCharpoly`
  ({forward}`LinearMap.polyCharpoly_map_aeval`).
* {forward}`LinearMap.detPoly_congr`: families intertwined by a linear equivalence have the same
  determinant polynomial; {forward}`LinearMap.detPoly_of_subsingleton`: on a subsingleton module it
  is $`1`.
* {forward}`LinearMap.isHomogeneous_detPoly`: $`\operatorname{detPoly}(\varphi, b)` is homogeneous
  of degree $`\operatorname{finrank}(R, M)`.
* {forward}`LinearMap.detPoly_eq_mul_of_exact`: the determinant polynomial is multiplicative in
  short exact sequences of free modules with compatible families.
* {forward}`LinearMap.detPoly_smulRight_id`: a family acting through scalars $`f(x)` has determinant
  polynomial the $`\operatorname{finrank}(R, M)`-th power of the linear form $`\sum_i f(b_i) X_i`.

## References

* R. E. Kottwitz, _Points on some Shimura varieties over finite fields_, J. Amer. Math. Soc. 5
  (1992), §5, p. 389, for the polynomial $`f` and the determinant condition.
* K.-W. Lan, _Arithmetic compactifications of PEL-type Shimura varieties_, London Math. Soc.
  Monographs 36 (2013), Definition 1.1.2.17, p. 19, for $`\operatorname{Det}_{O|M}`, and Remark
  1.1.2.11, p. 14, for why traces do not suffice in positive characteristic.
-/

public section

open Module MvPolynomial

namespace LinearMap

variable {R L M ι ι' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (φ : L →ₗ[R] Module.End R M) (b : Basis ι R L)

/-- *Change of basis for the generic characteristic polynomial.* For a second basis {lean}`b'` of
{lean}`L`, {lean}`polyCharpoly φ b'` is obtained from {lean}`polyCharpoly φ b` by substituting for
each coordinate $`X_i` the $`i`-th coordinate, with respect to {lean}`b`, of the generic element
$`\sum_j X_j \cdot b'_j`.

The substitution argument is adapted from the proof of
{name}`LinearMap.polyCharpoly_coeff_eq_zero_of_basis` in Mathlib's
{Lean.Doc.module}`Mathlib.Algebra.Module.LinearMap.Polynomial`. -/
theorem polyCharpoly_map_aeval (b' : Basis ι' R L) :
    (polyCharpoly φ b).map (aeval (LinearMap.id.toMvPolynomial b' b)).toRingHom =
      polyCharpoly φ b' := by
  classical
  let bₘ := Free.chooseBasis R M
  rw [polyCharpoly_eq_of_basis φ b bₘ, polyCharpoly_eq_of_basis φ b' bₘ, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun q ↦ ?_
  have : toMvPolynomial b' bₘ.end φ =
      fun i ↦ aeval (LinearMap.id.toMvPolynomial b' b) (toMvPolynomial b bₘ.end φ i) :=
    funext <| toMvPolynomial_comp b' b _ φ LinearMap.id
  simp [this, comp_aeval_apply]

/-- The *determinant polynomial* $`\operatorname{Det}_{O|M}` of a linear family
{lean}`φ : L →ₗ[R] Module.End R M` with respect to a basis {lean}`b` of {lean}`L`: the determinant
of the generic element $`\sum_i X_i \cdot \varphi(b_i)`
({forward}`LinearMap.detPoly_eq_det_sum_X_smul`). It is {lean}`(-1) ^ finrank R M` times the
constant coefficient of the generic characteristic polynomial {lean}`LinearMap.polyCharpoly φ b`. -/
noncomputable def detPoly : MvPolynomial ι R :=
  (-1) ^ finrank R M * (polyCharpoly φ b).coeff 0

theorem detPoly_def : detPoly φ b = (-1) ^ finrank R M * (polyCharpoly φ b).coeff 0 := (rfl)

/-- The determinant polynomial evaluates at the coordinates of {lean}`x` to the determinant of
{lean}`φ x`. -/
@[simp]
theorem eval_detPoly (x : L) : eval (b.repr x) (detPoly φ b) = (φ x).det := by
  simp [detPoly_def, polyCharpoly_coeff_eval, det_eq_sign_charpoly_coeff]

/-- The determinant polynomial evaluates at $`c : \iota \to R` to the determinant of {lean}`φ` at
the vector with coordinates {lean}`c`. -/
theorem eval_detPoly_eq_det (c : ι → R) :
    eval c (detPoly φ b) = (φ (b.equivFun.symm c)).det := by
  have hc : ⇑(b.repr (b.equivFun.symm c)) = c := funext fun i ↦ by
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [← eval_detPoly φ b, hc]

/-- At the coordinates of $`-x`, the determinant polynomial takes the value at $`0` of the
characteristic polynomial of {lean}`φ x`; the two signs {lean}`(-1) ^ finrank R M` cancel. -/
theorem eval_detPoly_neg_eq_charpoly_eval_zero (x : L) :
    eval (b.repr (-x)) (detPoly φ b) = (φ x).charpoly.eval 0 := by
  have h : (-φ x).det = (-1) ^ finrank R M * (φ x).det := by
    simpa using det_smul (-1 : R) (φ x)
  rw [eval_detPoly, map_neg, h, det_eq_sign_charpoly_coeff]
  simp [Polynomial.coeff_zero_eq_eval_zero, ← mul_assoc, ← mul_pow]

/-- The determinant polynomial is homogeneous of degree {lean}`finrank R M`. -/
theorem isHomogeneous_detPoly : (detPoly φ b).IsHomogeneous (finrank R M) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (detPoly φ b) 0]
    exact isHomogeneous_zero _ _ _
  have h := polyCharpoly_coeff_isHomogeneous φ b 0 (finrank R M) (zero_add _)
  rw [detPoly_def]
  rcases neg_one_pow_eq_or (MvPolynomial ι R) (finrank R M) with h1 | h1 <;> rw [h1]
  · simpa using h
  · simpa using h.neg

/-- *Independence of the basis.* For a second basis {lean}`b'` of {lean}`L`, {lean}`detPoly φ b'` is
obtained from {lean}`detPoly φ b` by substituting for each coordinate $`X_i` the $`i`-th coordinate,
with respect to {lean}`b`, of the generic element $`\sum_j X_j \cdot b'_j`. -/
theorem aeval_toMvPolynomial_detPoly (b' : Basis ι' R L) :
    aeval (LinearMap.id.toMvPolynomial b' b) (detPoly φ b) = detPoly φ b' := by
  rw [detPoly_def, detPoly_def, ← polyCharpoly_map_aeval φ b b', Polynomial.coeff_map]
  simp

open Algebra.TensorProduct in
/-- *Base change.* The determinant polynomial of the base change of {lean}`φ` to a commutative
{lean}`R`-algebra {lean}`A`, with respect to the base-changed basis, is the image of
{lean}`detPoly φ b` under {lean}`algebraMap R A`. -/
theorem detPoly_baseChange (A : Type*) [CommRing A] [Algebra R A] :
    detPoly (tensorProduct R A M M ∘ₗ φ.baseChange A) (basis A b) =
      MvPolynomial.map (algebraMap R A) (detPoly φ b) := by
  nontriviality A
  have := (algebraMap R A).domain_nontrivial
  rw [detPoly_def, detPoly_def, polyCharpoly_baseChange, Polynomial.coeff_map, finrank_baseChange]
  simp

/-- *Evaluation in an algebra.* In a commutative {lean}`R`-algebra {lean}`A`, the determinant
polynomial evaluates at $`c : \iota \to A` to the determinant over {lean}`A` of the element
$`\sum_i c_i \cdot \varphi(b_i)` of the family, acting on $`A \otimes_{R} M`. -/
theorem aeval_detPoly (A : Type*) [CommRing A] [Algebra R A] (c : ι → A) :
    aeval c (detPoly φ b) = (∑ i, c i • (φ (b i)).baseChange A).det := by
  rw [aeval_def, ← eval_map, ← detPoly_baseChange, eval_detPoly_eq_det]
  congr 1
  ext x
  simp [Basis.equivFun_symm_apply, TensorProduct.liftAux_tmul]

/-- The determinant polynomial is the determinant of the generic element
$`\sum_i X_i \cdot \varphi(b_i)` of the family, acting on
{lean}`TensorProduct R (MvPolynomial ι R) M`. -/
theorem detPoly_eq_det_sum_X_smul :
    detPoly φ b =
      (∑ i, (X i : MvPolynomial ι R) • (φ (b i)).baseChange (MvPolynomial ι R)).det := by
  rw [← aeval_detPoly, aeval_X_left_apply]

/-- *The characteristic polynomial from the determinant polynomial.* If $`u : L` acts as the
identity, then the characteristic polynomial of {lean}`φ x` is the determinant polynomial evaluated
in $`R[X]` at the coordinates of $`X \cdot u - x`: both are $`\det(X - \varphi(x))`. -/
theorem aeval_detPoly_eq_charpoly {u : L} (hu : φ u = 1) (x : L) :
    aeval (fun i ↦ Polynomial.X * Polynomial.C (b.repr u i) - Polynomial.C (b.repr x i))
      (detPoly φ b) = (φ x).charpoly := by
  classical
  -- Compare the matrices of both sides in the base change of a basis of `M` to `R[X]`.
  let bₘ := Free.chooseBasis R M
  have hT (y : L) : toMatrix bₘ bₘ (φ y) = ∑ i, b.repr y i • toMatrix bₘ bₘ (φ (b i)) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul]
  rw [aeval_detPoly, ← det_toMatrix (Algebra.TensorProduct.basis (Polynomial R) bₘ),
    ← charpoly_toMatrix (φ x) bₘ, Matrix.charpoly]
  congr 1
  refine Matrix.ext fun j k ↦ ?_
  have hdiag : Matrix.diagonal (fun _ ↦ (Polynomial.X : Polynomial R)) j k =
      Polynomial.X * Polynomial.C (toMatrix bₘ bₘ (φ u) j k) := by
    rw [hu, toMatrix_one, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.charmatrix_apply, hdiag, hT u, hT x]
  simp only [map_sum, Matrix.sum_apply, LinearEquiv.map_smul, toMatrix_baseChange,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Polynomial.algebraMap_eq, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The determinant polynomial of a family of endomorphisms of a subsingleton module is $`1`. -/
theorem detPoly_of_subsingleton [Subsingleton M] : detPoly φ b = 1 := by
  rw [detPoly_eq_det_sum_X_smul]
  exact det_eq_one_of_subsingleton _

/-- *Invariance under isomorphism.* Families of endomorphisms intertwined by a linear equivalence
{lean}`e : M ≃ₗ[R] N` have the same determinant polynomial. -/
theorem detPoly_congr {N : Type*} [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] {ψ : L →ₗ[R] Module.End R N} (e : M ≃ₗ[R] N)
    (h : ∀ x, e.toLinearMap ∘ₗ φ x = ψ x ∘ₗ e.toLinearMap) :
    detPoly φ b = detPoly ψ b := by
  have hψ : ∀ x, ψ x = e.toLinearMap ∘ₗ φ x ∘ₗ e.symm.toLinearMap := fun x ↦ by
    ext m
    simpa using (LinearMap.congr_fun (h x) (e.symm m)).symm
  simp only [detPoly_eq_det_sum_X_smul, hψ]
  rw [← det_conj _ (e.baseChange R (MvPolynomial ι R) M N)]
  congr 1
  ext m
  simp [baseChange_comp]

/-- *Scalar families.* If {lean}`L` acts on {lean}`M` through scalars, by $`x \mapsto f x \cdot id`
for a linear form {lean}`f`, the determinant polynomial is the {lean}`finrank R M`-th power of the
linear form $`\sum_i f(b_i) X_i`. -/
theorem detPoly_smulRight_id (f : L →ₗ[R] R) :
    detPoly (f.smulRight (LinearMap.id : Module.End R M)) b =
      (∑ i, C (f (b i)) * X i) ^ finrank R M := by
  nontriviality R
  rw [detPoly_eq_det_sum_X_smul]
  have : ∑ i, (X i : MvPolynomial ι R) •
      ((f.smulRight (LinearMap.id : Module.End R M)) (b i)).baseChange (MvPolynomial ι R) =
      (∑ i, C (f (b i)) * X i) • LinearMap.id := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [baseChange_smul, ← smul_eq_C_mul, smul_comm (X i : MvPolynomial ι R)]
  rw [this, det_smul, det_id, mul_one, finrank_baseChange]

/-- *Multiplicativity in short exact sequences.* Let $`0 \to M' \to M \to M'' \to 0` be a short
exact sequence of finite free modules, given by an injective {lean}`i`, a surjective {lean}`p` and
{lean}`Function.Exact i p`, and let {lean}`φ'`, {lean}`φ` and {lean}`φ''` be linear families of
endomorphisms of the three terms intertwined by {lean}`i` and {lean}`p`. Then
{lean}`detPoly φ b = detPoly φ' b * detPoly φ'' b`. -/
theorem detPoly_eq_mul_of_exact {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [Module.Free R M']
    [Module.Finite R M'] [AddCommGroup M''] [Module R M''] [Module.Free R M''] [Module.Finite R M'']
    {φ' : L →ₗ[R] Module.End R M'} {φ'' : L →ₗ[R] Module.End R M''}
    {i : M' →ₗ[R] M} {p : M →ₗ[R] M''} (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (hφ' : ∀ x, φ x ∘ₗ i = i ∘ₗ φ' x)
    (hφ'' : ∀ x, p ∘ₗ φ x = φ'' x ∘ₗ p) :
    detPoly φ b = detPoly φ' b * detPoly φ'' b := by
  -- Compare the determinants of the generic elements over the flat algebra `MvPolynomial ι R`,
  -- along the base change of the sequence, which stays short exact.
  simp only [detPoly_eq_det_sum_X_smul]
  set A := MvPolynomial ι R
  refine det_eq_det_mul_det_of_exact (i := i.baseChange A) (p := p.baseChange A) ?_ ?_ ?_ ?_ ?_
  · rw [baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i hi
  · rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact A hip hp
  · rw [baseChange_eq_lTensor]
    exact lTensor_surjective A hp
  · ext m
    simp [← comp_apply (φ _) i, hφ']
  · ext m
    simp [← comp_apply p (φ _), hφ'']

end LinearMap
