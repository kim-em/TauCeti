/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ConjugacyClass
public import TauCeti.NumberTheory.BinaryQuadraticForm.Split.Classes
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugacy classes of integer matrices with distinct integer eigenvalues

Let $`a \ne d` be integers. The integer matrices of trace $`a + d` and determinant
{forward_lean (ns := TauCeti.BinaryQuadraticForm)}`a d` are those with eigenvalues $`a` and $`d`;
their discriminant $`(a + d)^2 - 4 a d = (d - a)^2` is a nonzero square. When
{forward_lean (ns := TauCeti.BinaryQuadraticForm)}`a d > 0` they are the _split hyperbolic_ matrices
of the Eichler–Selberg trace formula. This file classifies them up to
$`\operatorname{SL}(2, \mathbb{Z})`-conjugacy.

The form $`Q_M = c x^2 + (d' - a') x y - b y^2` of {forward_lean}`M = !![a', b; c, d']`
({name}`TauCeti.BinaryQuadraticForm.ofMatrix`) has discriminant $`(d - a)^2`, and conjugation of
matrices of a fixed trace is the action on their forms
({name}`TauCeti.BinaryQuadraticForm.smul_eq_iff_ofConjAct_smul_ofMatrix_eq`). The form of the
upper-triangular matrix {forward_lean}`!![a, b; 0, d]` is the triangular form
$`(d - a) x y - b y^2`, so the classification of forms of square discriminant by triangular
representatives
({name}`TauCeti.BinaryQuadraticForm.exists_smul_eq_splitTriangularForm_of_discrim_eq_sq` and
{name}`TauCeti.BinaryQuadraticForm.exists_smul_splitTriangularForm_eq_iff`) gives:

* every such matrix is conjugate to {forward_lean}`!![a, b; 0, d]` for some $`0 \le b < |d - a|`,
  and {forward_lean}`!![a, b; 0, d]` and {forward_lean}`!![a, b'; 0, d]` are conjugate exactly when
  $`d - a \mid b - b'`, so there are exactly $`|d - a|` conjugacy classes;
* the centraliser of each such matrix in $`\operatorname{SL}(2, \mathbb{Z})` is $`\{\pm 1\}`, of
  order $`2`, because the automorphisms of a triangular form are $`\pm1`
  ({name}`TauCeti.BinaryQuadraticForm.smul_splitTriangularForm_eq_self_iff`), so every form of
  nonzero square discriminant has stabiliser of order $`2`
  ({name}`TauCeti.BinaryQuadraticForm.card_stabilizer_of_discrim_eq_sq`).

So each class has Popa and Zagier's automorphism weight $`2 / |Z_{\operatorname{SL}}(M)| = 1`. This
is the split counterpart of {name}`TauCeti.BinaryQuadraticForm.orbitRelQuotientTraceDetFiberEquiv`,
which treats the elliptic classes.

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.finEquivOrbitRelQuotientTraceDetFiber`: for $`a \ne d`, the
  bijection $`b \mapsto \left[\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}\right]` from
  $`\operatorname{Fin}(|d - a|)` onto the conjugacy classes of matrices of trace $`a + d` and
  determinant {forward_lean (ns := TauCeti.BinaryQuadraticForm)}`a d`.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.exists_smul_eq_upperTriangular`: every matrix of trace
  $`a + d` and determinant {forward_lean (ns := TauCeti.BinaryQuadraticForm)}`a d` is conjugate to
  some {forward_lean}`!![a, b; 0, d]` with $`0 \le b < |d - a|`.
* {forward}`TauCeti.BinaryQuadraticForm.exists_smul_upperTriangular_eq_iff`:
  {forward_lean}`!![a, b; 0, d]` and {forward_lean}`!![a, b'; 0, d]` are conjugate exactly when
  $`d - a \mid b - b'`.
* {forward}`TauCeti.BinaryQuadraticForm.card_orbitRel_quotient_traceDetFiber_add_mul`: there are
  $`|d - a|` conjugacy classes.
* {forward}`TauCeti.BinaryQuadraticForm.cardStabilizerOnOrbit_traceDetFiber_add_mul`: each of them
  has centraliser of order $`2`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327, §4.
* D. A. Cox, _Primes of the Form x² + ny²_, §7 (proper-equivalence conventions).
-/

public section

open Matrix MulAction ConjAct
open scoped MatrixGroups

namespace TauCeti

namespace BinaryQuadraticForm

variable {a d : ℤ}

/-- The upper-triangular matrix {lean}`!![a, b; 0, d]` has trace $`a + d` and determinant
{forward_lean}`a d`. -/
theorem upperTriangular_mem_traceDetFiber (a b d : ℤ) :
    !![a, b; 0, d] ∈ traceDetFiber (Fin 2) (a + d) (a * d) := by
  simp [mem_traceDetFiber, trace_fin_two, det_fin_two]

/-- The form of {lean}`!![a, b; 0, d]` is the triangular form $`(d - a) x y - b y^2`. -/
@[simp]
theorem ofMatrix_upperTriangular (a b d : ℤ) :
    ofMatrix !![a, b; 0, d] = splitTriangularForm (d - a) (-b) := by
  ext <;> simp [ofMatrix_a, ofMatrix_b, ofMatrix_c, splitTriangularForm_def]

/-- A matrix of trace $`a + d` and determinant {forward_lean}`a d` has a form of discriminant
$`(d - a)^2`. -/
theorem discrim_ofMatrix_of_mem_traceDetFiber {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ traceDetFiber (Fin 2) (a + d) (a * d)) : (ofMatrix M).discrim = (d - a) ^ 2 := by
  rw [discrim_ofMatrix, (mem_traceDetFiber.1 hM).1, (mem_traceDetFiber.1 hM).2]
  ring

/-- *Upper-triangular representatives*: if $`a \ne d`, every integer matrix of trace $`a + d` and
determinant {forward_lean}`a d` is $`\operatorname{SL}(2, \mathbb{Z})`-conjugate to
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` for some $`0 \le b < |d - a|`. -/
theorem exists_smul_eq_upperTriangular (h : a ≠ d) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ traceDetFiber (Fin 2) (a + d) (a * d)) :
    ∃ g : ConjAct SL(2, ℤ), ∃ b : ℤ, 0 ≤ b ∧ b < |d - a| ∧ g • M = !![a, b; 0, d] := by
  have hs : d - a ≠ 0 := sub_ne_zero.2 h.symm
  obtain ⟨γ, c, -, -, hγ⟩ := exists_smul_eq_splitTriangularForm_of_discrim_eq_sq _ hs
    (discrim_ofMatrix_of_mem_traceDetFiber hM)
  -- `-b` must be congruent to `c` modulo `d - a`; take `b` the least residue of `-c`
  obtain ⟨τ, hτ⟩ := (exists_smul_splitTriangularForm_eq_iff (d - a) c (-(-c % (d - a)))).2 <| by
    simpa [sub_eq_add_neg, add_comm] using (Int.dvd_self_sub_emod (x := -c) (m := d - a)).neg_right
  refine ⟨toConjAct (τ * γ), -c % (d - a), Int.emod_nonneg _ hs, Int.emod_lt_abs _ hs, ?_⟩
  rw [smul_eq_iff_ofConjAct_smul_ofMatrix_eq (by simp [(mem_traceDetFiber.1 hM).1, trace_fin_two]),
    ofConjAct_toConjAct, mul_smul, hγ, hτ, ofMatrix_upperTriangular]

/-- *Conjugacy of upper-triangular matrices*: the matrices {lean}`!![a, b; 0, d]` and
{lean}`!![a, b'; 0, d]` are $`\operatorname{SL}(2, \mathbb{Z})`-conjugate exactly when
$`d - a \mid b - b'`. -/
theorem exists_smul_upperTriangular_eq_iff (b b' : ℤ) :
    (∃ g : ConjAct SL(2, ℤ), g • !![a, b; 0, d] = !![a, b'; 0, d]) ↔ d - a ∣ b - b' := by
  have htr : (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).trace = (!![a, b'; 0, d]).trace := by
    simp [trace_fin_two]
  simp_rw [smul_eq_iff_ofConjAct_smul_ofMatrix_eq htr, ofMatrix_upperTriangular]
  rw [toConjAct.surjective.exists]
  simp_rw [ofConjAct_toConjAct]
  rw [exists_smul_splitTriangularForm_eq_iff, neg_sub_neg, dvd_sub_comm]

/-- The map $`b \mapsto \left[\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}\right]` from
$`\operatorname{Fin}(|d - a|)` to the conjugacy classes of matrices of trace $`a + d` and
determinant {forward_lean}`a d`. -/
private def upperTriangularClass (a d : ℤ) (b : Fin (d - a).natAbs) :
    orbitRel.Quotient (ConjAct SL(2, ℤ)) (traceDetFiber (Fin 2) (a + d) (a * d)) :=
  Quotient.mk'' ⟨!![a, (b : ℤ); 0, d], upperTriangular_mem_traceDetFiber a b d⟩

private theorem upperTriangularClass_bijective (h : a ≠ d) :
    Function.Bijective (upperTriangularClass a d) := by
  refine ⟨fun i j hij ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Quotient.exact' hij
    -- `d - a` divides `j - i`, and `|j - i| < |d - a|`
    have hdvd := (exists_smul_upperTriangular_eq_iff j i).1 ⟨g, congrArg Subtype.val hg⟩
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    exact Fin.ext (by omega)
  · induction X using Quotient.inductionOn with
    | h M =>
      obtain ⟨g, b, hb₀, hb, hg⟩ := exists_smul_eq_upperTriangular h M.property
      refine ⟨⟨b.toNat, by have := Int.natCast_natAbs (d - a); omega⟩,
        Quotient.sound' ⟨g, Subtype.ext ?_⟩⟩
      simp [hg, Int.toNat_of_nonneg hb₀]

/-- *The conjugacy classes of matrices with eigenvalues $`a \ne d`*:
$`b \mapsto \left[\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}\right]` is a bijection from
$`\operatorname{Fin}(|d - a|)` onto the $`\operatorname{SL}(2, \mathbb{Z})`-conjugacy classes of
integer matrices of trace $`a + d` and determinant {forward_lean}`a d`. -/
noncomputable def finEquivOrbitRelQuotientTraceDetFiber (h : a ≠ d) :
    Fin (d - a).natAbs ≃
      orbitRel.Quotient (ConjAct SL(2, ℤ)) (traceDetFiber (Fin 2) (a + d) (a * d)) :=
  .ofBijective _ (upperTriangularClass_bijective h)

/-- {lean}`finEquivOrbitRelQuotientTraceDetFiber h` sends {name}`b` to the class of
{lean}`!![a, b; 0, d]`. -/
@[simp]
theorem finEquivOrbitRelQuotientTraceDetFiber_apply (h : a ≠ d) (b : Fin (d - a).natAbs) :
    finEquivOrbitRelQuotientTraceDetFiber h b =
      Quotient.mk'' ⟨!![a, (b : ℤ); 0, d], upperTriangular_mem_traceDetFiber a b d⟩ :=
  (rfl)

/-- If $`a \ne d`, there are finitely many conjugacy classes of matrices of trace $`a + d` and
determinant {forward_lean}`a d`. -/
theorem finite_orbitRel_quotient_traceDetFiber_add_mul (h : a ≠ d) :
    Finite (orbitRel.Quotient (ConjAct SL(2, ℤ)) (traceDetFiber (Fin 2) (a + d) (a * d))) :=
  .of_equiv _ (finEquivOrbitRelQuotientTraceDetFiber h)

/-- *The number of split conjugacy classes*: if $`a \ne d`, there are exactly $`|d - a|`
$`\operatorname{SL}(2, \mathbb{Z})`-conjugacy classes of integer matrices of trace $`a + d` and
determinant {forward_lean}`a d`. -/
theorem card_orbitRel_quotient_traceDetFiber_add_mul (h : a ≠ d) :
    Nat.card (orbitRel.Quotient (ConjAct SL(2, ℤ)) (traceDetFiber (Fin 2) (a + d) (a * d))) =
      (d - a).natAbs := by
  rw [← Nat.card_congr (finEquivOrbitRelQuotientTraceDetFiber h), Nat.card_fin]

/-- *The centralisers are $`\pm1`*: if $`a \ne d`, the centraliser in
$`\operatorname{SL}(2, \mathbb{Z})` of an integer matrix of trace $`a + d` and determinant
{forward_lean}`a d` has order $`2`. So every such conjugacy class has automorphism weight
$`2 / |Z_{\operatorname{SL}}(M)| = 1`. -/
theorem cardStabilizerOnOrbit_traceDetFiber_add_mul (h : a ≠ d)
    (X : orbitRel.Quotient (ConjAct SL(2, ℤ)) (traceDetFiber (Fin 2) (a + d) (a * d))) :
    cardStabilizerOnOrbit X = 2 := by
  induction X using Quotient.inductionOn with
  | h M =>
    rw [cardStabilizerOnOrbit_mk, SubMulAction.stabilizer_of_subMul, ← card_stabilizer_ofMatrix]
    exact card_stabilizer_of_discrim_eq_sq (sub_ne_zero.2 h.symm)
      (discrim_ofMatrix_of_mem_traceDetFiber M.property)

end BinaryQuadraticForm

end TauCeti
