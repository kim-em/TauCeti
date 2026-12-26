/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjInvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant polynomials of the split Friedberg–Jacquet representation

For the symmetric pair $`(U(W_1 \oplus W_2), U(W_1) \times U(W_2))` the symmetric representation is
$`\operatorname{Hom}(W_2, W_1)` with $`(g_1, g_2) \cdot X = g_1 X g_2^{-1}`, and the signed
contraction is $`r_1(X) = -X X^{\tau}`, where $`X^{\tau}` is the Hermitian adjoint. Over the split
quadratic algebra $`E = F \times F`, or after extending scalars to a field splitting $`E`, a Hom map
becomes a pair of square matrices $`(A, B)`, its adjoint becomes $`(B, A)`, the two unitary groups
become $`\operatorname{GL}_n \times \operatorname{GL}_n` acting by

  $`(g, h) \cdot (A, B) = (g A h^{-1}, h B g^{-1})`,

and the signed contraction becomes $`(A, B) \mapsto -(A \cdot B)`.

This file determines, over an infinite field $`K`, the polynomial functions invariant under the
second group, and reduces those invariant under both groups to conjugation invariants on matrices.
Polynomial functions on pairs are $`K[n \times n \oplus n \times n]`: the variable
$`X(\operatorname{inl}(i, j))` is the entry $`A_{i j}` and $`X(\operatorname{inr}(i, j))` is the
entry $`B_{i j}`; a pair is evaluated through {name}`Sum.elim` of
$`(i, j) \mapsto A_{i j}` and $`(i, j) \mapsto B_{i j}`.

* *The quotient by the second group.* A polynomial is invariant under
  $`h \cdot (A, B) = (A h^{-1}, h B)` exactly when it is a polynomial in the entries of
  $`-(A \cdot B)`, and that polynomial is unique
  ({forward}`TauCeti.FriedbergJacquet.Split.range_contractionPullback`,
  {forward}`TauCeti.FriedbergJacquet.Split.contractionPullback_injective`). So pulling back along
  the signed contraction is an isomorphism from the polynomial functions on matrices onto the
  invariant ring ({forward}`TauCeti.FriedbergJacquet.Split.rightInvariantsEquiv`): the contraction
  is the categorical quotient by the second group, and it is equivariant for the first group acting
  on matrices by conjugation
  ({forward}`TauCeti.FriedbergJacquet.Split.eval_contractionPullback_mul_mul_inv`).
* *The quotient by both groups.* Consequently a polynomial is invariant under both groups exactly
  when it is the pullback of a conjugation-invariant polynomial function on matrices
  ({forward}`TauCeti.FriedbergJacquet.Split.mem_invariants_iff_exists_contractionPullback`), so
  pulling back along the signed contraction is an isomorphism from the conjugation invariants
  {name}`TauCeti.Matrix.conjInvariants` onto the invariants of both groups
  ({forward}`TauCeti.FriedbergJacquet.Split.invariantsEquiv`). This reduces the quotient to the
  adjoint quotient of $`gl_n`.
* *The quotient is affine space.* By Chevalley restriction for $`gl_n`
  ({name}`TauCeti.Matrix.range_charpolyCoeffAlgHom`), the invariants of both groups are exactly the
  polynomials in the coefficients $`c_0, \ldots, c_{d-1}`, $`d = \operatorname{card}(n)`, of the
  characteristic polynomial of the signed contraction $`-(A \cdot B)`, and these coefficients are
  algebraically independent
  ({forward}`TauCeti.FriedbergJacquet.Split.range_contractionPullback_comp_charpolyCoeffAlgHom`,
  {forward}`TauCeti.FriedbergJacquet.Split.charpolyCoeffInvariantsEquiv`). So the categorical
  quotient by both groups is the affine space $`\mathbb{A}^d`, with quotient map the non-leading
  coefficients of the characteristic polynomial of $`-(A \cdot B)`.

The proof is the classical one. If $`B` is invertible, acting by $`h = B^{-1}` moves $`(A, B)` to
$`(A \cdot B, 1)`, so an invariant $`P` satisfies $`P(A, B) = P(A \cdot B, 1)`; the polynomial
$`Q(Z) = P(-Z, 1)`, the pullback of $`P` along the section $`Z \mapsto (-Z, 1)` of the contraction
({forward}`TauCeti.FriedbergJacquet.Split.sectionPullback`), therefore agrees with $`P` on the pairs
with $`B` invertible. Multiplying by the generic determinant of $`B` turns this into an identity at
every point, hence into an identity of polynomials over an infinite field, and the generic
determinant is a nonzero element of a domain.

The field must be infinite: over $`\mathbb{F}_2` in rank one $`\operatorname{GL}_1` is trivial,
every polynomial is invariant, and $`A` is not a polynomial in $`A \cdot B`. Over $`\mathbb{Z}`,
where $`\operatorname{GL}_1 = \{\pm 1\}`, the invariant $`A^2` is not a polynomial in $`A \cdot B`
either.

All declarations describe the split coordinate model, so they live in the namespace
TauCeti.FriedbergJacquet.Split; the unqualified Friedberg–Jacquet names are left for the
nonsplit Hermitian model.

## Main definitions

* {forward}`TauCeti.FriedbergJacquet.Split.contractionPullback`: the pullback of polynomial
  functions along the signed contraction $`(A, B) \mapsto -(A \cdot B)`.
* {forward}`TauCeti.FriedbergJacquet.Split.sectionPullback`: the pullback along its section
  $`Z \mapsto (-Z, 1)`.
* {forward}`TauCeti.FriedbergJacquet.Split.rightInvariants`,
  {forward}`TauCeti.FriedbergJacquet.Split.invariants`: the polynomials invariant under the second
  group, and under both groups.
* {forward}`TauCeti.FriedbergJacquet.Split.rightInvariantsEquiv`: the isomorphism from polynomial
  functions on matrices onto the invariants of the second group.
* {forward}`TauCeti.FriedbergJacquet.Split.invariantsEquiv`: the isomorphism from the conjugation
  invariants onto the invariants of both groups.
* {forward}`TauCeti.FriedbergJacquet.Split.charpolyCoeffInvariantsEquiv`: the isomorphism from the
  polynomial ring $`K[c_0, \ldots, c_{d-1}]`, $`d` the {name}`Fintype.card` of $`n`, onto the
  invariants of both groups, sending $`c_i` to the $`i`-th coefficient of the characteristic
  polynomial of $`-(A \cdot B)`.

## Main results

* {forward}`TauCeti.FriedbergJacquet.Split.sectionPullback_comp_contractionPullback`: the section
  splits the pullback, which is therefore injective.
* {forward}`TauCeti.FriedbergJacquet.Split.range_contractionPullback`: the invariants of the second
  group are exactly the pullbacks along the signed contraction.
* {forward}`TauCeti.FriedbergJacquet.Split.contractionPullback_mem_invariants_iff`,
  {forward}`TauCeti.FriedbergJacquet.Split.map_contractionPullback_conjInvariants` and
  {forward}`TauCeti.FriedbergJacquet.Split.mem_invariants_iff_exists_contractionPullback`: the
  invariants of both groups are exactly the pullbacks of conjugation-invariant polynomial functions
  on matrices.
* {forward}`TauCeti.FriedbergJacquet.Split.range_contractionPullback_comp_charpolyCoeffAlgHom`: the
  invariants of both groups are exactly the polynomials in the characteristic polynomial
  coefficients of $`-(A \cdot B)`.

## References

* S. Leslie, _The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods_,
  Ann. of Math. 201 (2025), 551–645, §2.1, Proposition 2.1 and Lemma 2.2 (arXiv:1911.07907v3).
-/

public section

open MvPolynomial

namespace TauCeti.FriedbergJacquet.Split

section CommRing

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

/-- The pullback of polynomial functions along the signed contraction $`(A, B) \mapsto -(A \cdot B)`
from pairs of square matrices to square matrices: it sends the entry $`Z_{i j}` to the entry
$`(i, j)` of $`-(A \cdot B)`. -/
noncomputable def contractionPullback :
    MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n ⊕ n × n) R :=
  aeval fun p => -∑ k, X (Sum.inl (p.1, k)) * X (Sum.inr (k, p.2))

/-- The pullback of polynomial functions along the section $`Z \mapsto (-Z, 1)` of the signed
contraction. -/
noncomputable def sectionPullback :
    MvPolynomial (n × n ⊕ n × n) R →ₐ[R] MvPolynomial (n × n) R :=
  aeval <| Sum.elim (fun p => -X p) fun p => if p.1 = p.2 then 1 else 0

variable {R n}

omit [DecidableEq n] in
/-- The pullback along the signed contraction sends the variable $`Z_{i j}` to the entry $`(i, j)`
of $`-(A \cdot B)`. -/
@[simp]
theorem contractionPullback_X (p : n × n) :
    contractionPullback R n (X p) = -∑ k, X (Sum.inl (p.1, k)) * X (Sum.inr (k, p.2)) :=
  aeval_X _ _

omit [Fintype n] in
/-- The pullback along the section sends the variable $`A_{i j}` to $`-Z_{i j}`. -/
@[simp]
theorem sectionPullback_X_inl (p : n × n) : sectionPullback R n (X (Sum.inl p)) = -X p :=
  aeval_X _ _

omit [Fintype n] in
/-- The pullback along the section sends the variable $`B_{i j}` to the entry $`(i, j)` of $`1`. -/
@[simp]
theorem sectionPullback_X_inr (p : n × n) :
    sectionPullback R n (X (Sum.inr p)) = if p.1 = p.2 then 1 else 0 :=
  aeval_X _ _

omit [DecidableEq n] in
/-- The value of a pullback along the signed contraction at a pair $`(A, B)` is the value of the
original polynomial at $`-(A \cdot B)`. -/
@[simp]
theorem eval_contractionPullback (A B : Matrix n n R) (Q : MvPolynomial (n × n) R) :
    eval (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) (contractionPullback R n Q) =
      eval (fun p => (-(A * B)) p.1 p.2) Q := by
  simp only [contractionPullback, map_aeval]
  congr 1
  ext i <;> simp [Matrix.mul_apply]

omit [Fintype n] in
/-- The value of a pullback along the section at {lean}`Z` is the value of the original polynomial
at the pair $`(-Z, 1)`. -/
@[simp]
theorem eval_sectionPullback (Z : Matrix n n R) (P : MvPolynomial (n × n ⊕ n × n) R) :
    eval (fun p => Z p.1 p.2) (sectionPullback R n P) =
      eval (Sum.elim (fun p => (-Z) p.1 p.2) fun p => (1 : Matrix n n R) p.1 p.2) P := by
  simp only [sectionPullback, map_aeval]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
  rintro (p | p) <;> simp [Matrix.one_apply, apply_ite (eval _)]

variable (R n) in
/-- The section $`Z \mapsto (-Z, 1)` splits the signed contraction, so pulling back along the
contraction and then along the section is the identity. -/
@[simp]
theorem sectionPullback_comp_contractionPullback :
    (sectionPullback R n).comp (contractionPullback R n) = AlgHom.id R _ := by
  ext p : 2
  simp [contractionPullback, sectionPullback, mul_ite, Finset.sum_ite_eq']

/-- Pulling back along the signed contraction and then along its section is the identity. -/
@[simp]
theorem sectionPullback_contractionPullback (Q : MvPolynomial (n × n) R) :
    sectionPullback R n (contractionPullback R n Q) = Q :=
  DFunLike.congr_fun (sectionPullback_comp_contractionPullback R n) Q

omit [DecidableEq n] in
/-- Pulling back along the signed contraction is injective. -/
theorem contractionPullback_injective : Function.Injective (contractionPullback R n) := by
  classical
  exact Function.LeftInverse.injective sectionPullback_contractionPullback

variable (R n)

/-- The polynomial functions on pairs $`(A, B)` of square matrices that are invariant under the
action $`h \cdot (A, B) = (A \cdot h^{-1}, h \cdot B)` of {lean}`GL n R`. This is invariance at
points, not as polynomials: over an infinite field the two agree, but over a finite ring this
subalgebra can be larger. -/
def rightInvariants : Subalgebra R (MvPolynomial (n × n ⊕ n × n) R) where
  carrier := {P | ∀ (h : GL n R) (A B : Matrix n n R),
    eval (Sum.elim (fun p => (A * (h⁻¹ : GL n R)) p.1 p.2)
      fun p => ((h : Matrix n n R) * B) p.1 p.2) P =
        eval (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) P}
  mul_mem' hP hQ h A B := by simp only [map_mul, hP h A B, hQ h A B]
  add_mem' hP hQ h A B := by simp only [map_add, hP h A B, hQ h A B]
  algebraMap_mem' c h A B := by simp

/-- The polynomial functions on pairs $`(A, B)` of square matrices that are invariant under the
action $`(g, h) \cdot (A, B) = (g \cdot A \cdot h^{-1}, h \cdot B \cdot g^{-1})` of
{lean}`GL n R × GL n R`. This is invariance at points, not as polynomials: over an infinite field
the two agree, but over a finite ring this subalgebra can be larger. -/
def invariants : Subalgebra R (MvPolynomial (n × n ⊕ n × n) R) where
  carrier := {P | ∀ (g h : GL n R) (A B : Matrix n n R),
    eval (Sum.elim (fun p => ((g : Matrix n n R) * A * (h⁻¹ : GL n R)) p.1 p.2)
      fun p => ((h : Matrix n n R) * B * (g⁻¹ : GL n R)) p.1 p.2) P =
        eval (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) P}
  mul_mem' hP hQ g h A B := by simp only [map_mul, hP g h A B, hQ g h A B]
  add_mem' hP hQ g h A B := by simp only [map_add, hP g h A B, hQ g h A B]
  algebraMap_mem' c g h A B := by simp

variable {R n}

/-- Membership in {name}`TauCeti.FriedbergJacquet.Split.rightInvariants`, unfolded. -/
theorem mem_rightInvariants_iff {P : MvPolynomial (n × n ⊕ n × n) R} :
    P ∈ rightInvariants R n ↔ ∀ (h : GL n R) (A B : Matrix n n R),
      eval (Sum.elim (fun p => (A * (h⁻¹ : GL n R)) p.1 p.2)
        fun p => ((h : Matrix n n R) * B) p.1 p.2) P =
          eval (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) P :=
  Iff.rfl

/-- Membership in {name}`TauCeti.FriedbergJacquet.Split.invariants`, unfolded. -/
theorem mem_invariants_iff {P : MvPolynomial (n × n ⊕ n × n) R} :
    P ∈ invariants R n ↔ ∀ (g h : GL n R) (A B : Matrix n n R),
      eval (Sum.elim (fun p => ((g : Matrix n n R) * A * (h⁻¹ : GL n R)) p.1 p.2)
        fun p => ((h : Matrix n n R) * B * (g⁻¹ : GL n R)) p.1 p.2) P =
          eval (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) P :=
  Iff.rfl

/-- Invariance under both groups implies invariance under the second. -/
theorem invariants_le_rightInvariants : invariants R n ≤ rightInvariants R n := fun P hP h A B ↦
  by simpa using hP 1 h A B

/-- The signed contraction is equivariant: acting on a pair by $`(g, h)` conjugates its signed
contraction by {lean}`g`. -/
theorem eval_contractionPullback_mul_mul_inv (g h : GL n R) (A B : Matrix n n R)
    (Q : MvPolynomial (n × n) R) :
    eval (Sum.elim (fun p => ((g : Matrix n n R) * A * (h⁻¹ : GL n R)) p.1 p.2)
      fun p => ((h : Matrix n n R) * B * (g⁻¹ : GL n R)) p.1 p.2) (contractionPullback R n Q) =
        eval (fun p => ((g : Matrix n n R) * -(A * B) * (g⁻¹ : GL n R)) p.1 p.2) Q := by
  have key : -((g : Matrix n n R) * A * (h⁻¹ : GL n R) *
      ((h : Matrix n n R) * B * (g⁻¹ : GL n R))) =
        (g : Matrix n n R) * -(A * B) * (g⁻¹ : GL n R) := by
    simp [Matrix.mul_assoc]
  rw [eval_contractionPullback, key]

/-- Every pullback along the signed contraction is invariant under the second group. -/
theorem contractionPullback_mem_rightInvariants (Q : MvPolynomial (n × n) R) :
    contractionPullback R n Q ∈ rightInvariants R n := fun h A B ↦ by
  simpa using eval_contractionPullback_mul_mul_inv 1 h A B Q

/-- A pullback along the signed contraction is invariant under both groups exactly when the
original polynomial function on matrices is invariant under conjugation. -/
theorem contractionPullback_mem_invariants_iff {Q : MvPolynomial (n × n) R} :
    contractionPullback R n Q ∈ invariants R n ↔ Q ∈ Matrix.conjInvariants R n := by
  rw [Matrix.mem_conjInvariants_iff]
  refine ⟨fun hQ g Z ↦ ?_, fun hQ g h A B ↦ ?_⟩
  · have := hQ g g (-Z) 1
    rw [eval_contractionPullback_mul_mul_inv, eval_contractionPullback] at this
    simpa only [Matrix.mul_one, neg_neg] using this
  · rw [eval_contractionPullback_mul_mul_inv, eval_contractionPullback, hQ]

end CommRing

section Field

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Over an infinite field, an invariant of the second group is the pullback, along the signed
contraction, of its pullback along the section $`Z \mapsto (-Z, 1)`. -/
theorem contractionPullback_sectionPullback_of_mem_rightInvariants [Infinite K]
    {P : MvPolynomial (n × n ⊕ n × n) K} (hP : P ∈ rightInvariants K n) :
    contractionPullback K n (sectionPullback K n P) = P := by
  -- Multiply by the generic determinant of `B`: the identity then holds at every point.
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).mpr
    (Matrix.det_mvPolynomialX_ne_zero n K)) (MvPolynomial.funext fun x ↦ ?_)
  set A : Matrix n n K := Matrix.of fun i j => x (Sum.inl (i, j))
  set B : Matrix n n K := Matrix.of fun i j => x (Sum.inr (i, j))
  have hx : x = Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2 := by
    ext (p | p) <;> simp [A, B]
  rw [map_mul, map_mul, eval_rename, Matrix.eval_det_mvPolynomialX]
  simp only [Function.comp_apply]
  by_cases hB : B.det = 0
  · rw [hB, zero_mul, zero_mul]
  congr 1
  -- On the pairs with `B` invertible, act by `h = B⁻¹` to move `(A, B)` to `(A * B, 1)`.
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have := hP (Matrix.GeneralLinearGroup.mkOfDetNeZero B hB)⁻¹ A B
  simp only [inv_inv, Matrix.coe_units_inv, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, hBB]
    at this
  rw [hx, eval_contractionPullback, eval_sectionPullback, neg_neg, ← this]

/-- *The quotient by the second group.* Over an infinite field, the polynomial functions on pairs of
square matrices invariant under $`h \cdot (A, B) = (A \cdot h^{-1}, h \cdot B)` are exactly the
pullbacks along the signed contraction $`(A, B) \mapsto -(A \cdot B)`. -/
theorem range_contractionPullback [Infinite K] :
    (contractionPullback K n).range = rightInvariants K n :=
  le_antisymm (by rintro _ ⟨Q, rfl⟩; exact contractionPullback_mem_rightInvariants Q)
    fun P hP ↦ ⟨_, contractionPullback_sectionPullback_of_mem_rightInvariants hP⟩

variable (K n) in
/-- Over an infinite field, pulling back along the signed contraction is an isomorphism from the
polynomial functions on square matrices onto the polynomial functions on pairs invariant under
$`h \cdot (A, B) = (A \cdot h^{-1}, h \cdot B)`. -/
noncomputable def rightInvariantsEquiv [Infinite K] :
    MvPolynomial (n × n) K ≃ₐ[K] rightInvariants K n :=
  (AlgEquiv.ofInjective _ contractionPullback_injective).trans
    (Subalgebra.equivOfEq _ _ range_contractionPullback)

@[simp]
theorem coe_rightInvariantsEquiv_apply [Infinite K] (Q : MvPolynomial (n × n) K) :
    (rightInvariantsEquiv K n Q : MvPolynomial (n × n ⊕ n × n) K) = contractionPullback K n Q := by
  simp [rightInvariantsEquiv]

@[simp]
theorem rightInvariantsEquiv_symm_apply [Infinite K] (P : rightInvariants K n) :
    (rightInvariantsEquiv K n).symm P = sectionPullback K n P :=
  (rightInvariantsEquiv K n).symm_apply_eq.mpr <| Subtype.ext <|
    (contractionPullback_sectionPullback_of_mem_rightInvariants P.property).symm

/-- *The quotient by both groups.* Over an infinite field, a polynomial function on pairs of square
matrices is invariant under
$`(g, h) \cdot (A, B) = (g \cdot A \cdot h^{-1}, h \cdot B \cdot g^{-1})` exactly when it is the
pullback along the signed contraction of a polynomial function on matrices invariant under
conjugation. -/
theorem mem_invariants_iff_exists_contractionPullback [Infinite K]
    {P : MvPolynomial (n × n ⊕ n × n) K} :
    P ∈ invariants K n ↔ ∃ Q ∈ Matrix.conjInvariants K n, contractionPullback K n Q = P := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hPQ := contractionPullback_sectionPullback_of_mem_rightInvariants
      (invariants_le_rightInvariants hP)
    refine ⟨sectionPullback K n P, ?_, hPQ⟩
    rw [← contractionPullback_mem_invariants_iff, hPQ]
    exact hP
  · rintro ⟨Q, hQ, rfl⟩
    exact contractionPullback_mem_invariants_iff.mpr hQ

/-- Over an infinite field, the image of the conjugation invariants under the pullback along the
signed contraction is the subalgebra of invariants of both groups. -/
theorem map_contractionPullback_conjInvariants [Infinite K] :
    (Matrix.conjInvariants K n).map (contractionPullback K n) = invariants K n := by
  ext P
  simp [mem_invariants_iff_exists_contractionPullback]

variable (K n) in
/-- Over an infinite field, pulling back along the signed contraction is an isomorphism from the
conjugation-invariant polynomial functions on square matrices onto the polynomial functions on
pairs invariant under $`(g, h) \cdot (A, B) = (g \cdot A \cdot h^{-1}, h \cdot B \cdot g^{-1})`. -/
noncomputable def invariantsEquiv [Infinite K] : Matrix.conjInvariants K n ≃ₐ[K] invariants K n :=
  ((Matrix.conjInvariants K n).equivMapOfInjective _ contractionPullback_injective).trans
    (Subalgebra.equivOfEq _ _ map_contractionPullback_conjInvariants)

@[simp]
theorem coe_invariantsEquiv_apply [Infinite K] (Q : Matrix.conjInvariants K n) :
    (invariantsEquiv K n Q : MvPolynomial (n × n ⊕ n × n) K) = contractionPullback K n Q := by
  simp [invariantsEquiv]

@[simp]
theorem coe_invariantsEquiv_symm_apply [Infinite K] (P : invariants K n) :
    ((invariantsEquiv K n).symm P : MvPolynomial (n × n) K) = sectionPullback K n P := by
  conv_rhs => rw [← (invariantsEquiv K n).apply_symm_apply P, coe_invariantsEquiv_apply,
    sectionPullback_contractionPullback]

/-- *The invariants of both groups are generated by the characteristic polynomial coefficients.*
Over an infinite field, the polynomial functions on pairs of square matrices invariant under
$`(g, h) \cdot (A, B) = (g \cdot A \cdot h^{-1}, h \cdot B \cdot g^{-1})` are exactly the
polynomials in the coefficients $`c_0, \ldots, c_{d-1}`, $`d = \operatorname{card}(n)`, of the
characteristic polynomial of the signed contraction $`-(A \cdot B)`. Algebraic independence of these
coefficients, which makes the quotient affine space, is
{forward}`TauCeti.FriedbergJacquet.Split.charpolyCoeffInvariantsEquiv`. -/
theorem range_contractionPullback_comp_charpolyCoeffAlgHom [Infinite K] :
    ((contractionPullback K n).comp (Matrix.charpolyCoeffAlgHom K n)).range = invariants K n := by
  rw [AlgHom.range_comp, Matrix.range_charpolyCoeffAlgHom, map_contractionPullback_conjInvariants]

variable (K n) in
/-- *The quotient by both groups is affine space.* Over an infinite field, the isomorphism from the
polynomial ring $`K[c_0, \ldots, c_{d-1}]`, $`d` the {name}`Fintype.card` of $`n`, onto the
polynomial functions on pairs of square matrices invariant under
$`(g, h) \cdot (A, B) = (g \cdot A \cdot h^{-1}, h \cdot B \cdot g^{-1})`, sending $`c_i` to the
$`i`-th coefficient of the characteristic polynomial of the signed contraction $`-(A \cdot B)`. -/
noncomputable def charpolyCoeffInvariantsEquiv [Infinite K] :
    MvPolynomial (Fin (Fintype.card n)) K ≃ₐ[K] invariants K n :=
  (Matrix.conjInvariantsEquiv K n).trans (invariantsEquiv K n)

@[simp]
theorem coe_charpolyCoeffInvariantsEquiv_apply [Infinite K]
    (Q : MvPolynomial (Fin (Fintype.card n)) K) :
    (charpolyCoeffInvariantsEquiv K n Q : MvPolynomial (n × n ⊕ n × n) K) =
      contractionPullback K n (Matrix.charpolyCoeffAlgHom K n Q) := by
  simp [charpolyCoeffInvariantsEquiv]

/-- The inverse of {name}`TauCeti.FriedbergJacquet.Split.charpolyCoeffInvariantsEquiv` restricts an
invariant along the section $`Z \mapsto (-Z, 1)` and then to companion matrices. -/
@[simp]
theorem charpolyCoeffInvariantsEquiv_symm_apply [Infinite K] (P : invariants K n) :
    (charpolyCoeffInvariantsEquiv K n).symm P =
      Matrix.companionPullback K n (sectionPullback K n P) := by
  simp [charpolyCoeffInvariantsEquiv]

end Field

end TauCeti.FriedbergJacquet.Split
