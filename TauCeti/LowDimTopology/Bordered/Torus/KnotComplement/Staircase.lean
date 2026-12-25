/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Pairing
import TauCeti.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Staircase knot complexes and their surgeries

A knot $`K` in $`S^3` is an _L-space knot_ when some positive surgery on it has the smallest
possible $`\widehat{HF}`; torus knots such as $`T_{2,2k+1}` are examples. The knot Floer complex
$`CFK^-(K)` of an L-space knot is a _staircase_ (Ozsváth–Szabó): it has generators
$`x_0, x_1, \ldots, x_{2m}` with

$`\partial x_{2i+1} = U^{s_i} x_{2i} + x_{2i+2}`, for $`0 \le i < m`,

for positive step lengths $`s_0, \ldots, s_{m-1}` read off from the Alexander polynomial. The
horizontal step $`x_{2i+1} \to x_{2i}` has length $`s_i`, and the vertical step
$`x_{2i+1} \to x_{2i+2}`, which lowers the Alexander grading by its length, has length $`s_{m-1-i}`
by the symmetry of knot Floer homology. The basis $`x` is both vertically and horizontally
simplified: the vertical arrows $`x_{2i+1} \to x_{2i+2}` leave $`\xi_0 = x_0` unpaired and the
horizontal arrows $`x_{2i+1} \to x_{2i}` leave $`\eta_0 = x_{2m}` unpaired. The genus of $`K` and
its invariant $`\tau` are both $`g = s_0 + \cdots + s_{m-1}`.

This file records these data as the simplified arrow data
{forward}`TauCeti.SimplifiedKnotComplex.staircase` of $`s`, for any step lengths
$`s \colon \operatorname{Fin}(m) \to \mathbb{N}^+`, and computes the fillings of the resulting type
$`D` structures of knot complements with the solid-torus modules $`M_0` and $`M_{\infty}` in every
framing. For $`m = 1` and $`s_0 = 1` these are the data of the right-handed trefoil
({forward}`TauCeti.SimplifiedKnotComplex.rightHandedTrefoil`), whose surgeries are read off as
special cases, and the constant step length $`1` gives the torus knots $`T_{2,2m+1}`.

* *Boundedness.* For $`m \ge 1`, $`\xi_0 \ne \eta_0`, so the type $`D` structure of the complement
  is bounded in every framing ({forward}`TauCeti.SimplifiedKnotComplex.isBounded_typeD_staircase`),
  unlike that of the unknot in the positive framings: every box tensor product below is a finite
  sum.
* *The filling with $`M_{\infty}`.* The horizontal arrows pair off every generator other than
  $`\eta_0`, so the filling has homology of rank $`1`, the rank of $`\widehat{HF}(S^3)`, in every
  framing
  ({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_staircase`).
* *The filling with $`M_0`.* Its homology has rank $`n` when $`2g < n`, rank $`4g - 2 - n` when
  $`n < 2g` and, through the bounded model {name}`TauCeti.SimplifiedKnotComplex.boundedTypeD`, rank
  $`2g` at the framing $`n = 2g`. These are the ranks of $`\widehat{HF}` of the surgeries
  $`S^3_n(K)` on an L-space knot of genus $`g`: $`n` exactly when $`2g - 1 \le n`, the surgeries
  which are L-spaces, and $`n + 2(2g - 1 - n)` below. The matrix
  {name}`TauCeti.SimplifiedKnotComplex.surgeryMatrix` of the filling has no entry from a horizontal
  arrow to a vertical arrow, since the targets $`x_{2i}` of the first never meet the sources
  $`x_{2i+1}` of the second; its only nonzero entries come from the unstable chain, through the
  horizontal arrow $`x_1 \to x_0` ending at $`\xi_0 = x_0` when $`n \le 2g`, and at $`n = 2g` from
  the arrow $`\nu_0 \to \iota_1 \otimes \nu_1` of the bounded model. So it has rank $`1` when
  $`n \le 2g` and vanishes when $`2g < n`
  ({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_lt`,
  {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_gt`,
  {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_staircase`).

These are computations with the algebraic modules and structures: that the staircase is the knot
Floer complex of an L-space knot, and that the pairings are $`\widehat{HF}` of the filled manifolds,
rest on the holomorphic theory and are not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex.staircase`: the staircase arrow data with step lengths
  $`s`.
* {forward}`TauCeti.SimplifiedKnotComplex.rightHandedTrefoil`: the staircase with the single step
  length $`1`, the data of the knot Floer complex of the right-handed trefoil.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.isBounded_typeD_staircase`: the type $`D` structure of the
  complement is bounded in every framing.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_staircase`: the
  filling with $`M_{\infty}` has homology of rank $`1`.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_gt`,
  {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_lt`
  and
  {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_staircase`:
  the filling with $`M_0` has homology of rank $`n`, $`4g - 2 - n` and $`2g` in the framings
  $`n > 2g`, $`n < 2g` and $`n = 2g`.
* In the namespace {name}`TauCeti.SimplifiedKnotComplex`,
  {forward (full := TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt)}`finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt`,
  {forward (full := TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two)}`finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two`
  and
  {forward (full := TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_rightHandedTrefoil)}`finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_rightHandedTrefoil`:
  the surgeries on the right-handed trefoil give rank $`n` for $`n > 2`, $`2 - n` for $`n < 2` and
  $`2` for $`n = 2`.

## References

* P. S. Ozsváth and Z. Szabó, _On knot Floer homology and lens space surgeries_, Topology *44*
  (2005), [arXiv:math/0303017](https://arxiv.org/abs/math/0303017), Theorem 1.2 (the knot Floer
  homology of an L-space knot is determined by its Alexander polynomial).
* P. S. Ozsváth and Z. Szabó, _Knot Floer homology and integer surgeries_, Algebr. Geom. Topol. *8*
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) ($`\widehat{HF}` of the integer
  surgeries on a knot).
* M. Hedden and L. Watson, _On the geography and botany of knot Floer homology_, Selecta Math.
  (N.S.) *24* (2018), [arXiv:1404.6913](https://arxiv.org/abs/1404.6913) (the Alexander
  polynomial of an L-space knot of genus $`g` begins $`t^g - t^{g-1}`, so $`s_0 = 1`).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 and Appendix A, Theorem A.11 (the type $`D` structures of knot complements).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

namespace SimplifiedKnotComplex

section Staircase

variable (R : Type*) [CommRing R] {m : ℕ} (s : Fin m → ℕ+)

/-- *The staircase with step lengths {lean}`s`*: the staircase arrow data with generators
$`x_0, \ldots, x_{2m}`, $`x_j = \xi j`, and differential
$`\partial x_{2i+1} = U^{s_i} x_{2i} + x_{2i+2}`. The knot Floer complex $`CFK^-(K)` of every
L-space knot has this form for some {lean}`s`, but not every {lean}`s` arises from a knot: an
L-space knot forces $`s_0 = 1` (Hedden–Watson). The basis is both vertically and horizontally
simplified: the $`i`-th vertical arrow $`x_{2i+1} \to x_{2i+2}` has length $`s_{m-1-i}`, the $`i`-th
horizontal arrow $`x_{2i+1} \to x_{2i}` has length $`s_i`, $`\xi_0 = x_0`, $`\eta_0 = x_{2m}`, and
$`\tau = s_0 + \cdots + s_{m-1}`, the genus of the knot when {lean}`s` comes from a knot. -/
def staircase : SimplifiedKnotComplex R (Fin (2 * m + 1)) (Fin m) (Fin m) where
  basisChange := 1
  vertSource i := ⟨2 * i + 1, by omega⟩
  vertTarget i := ⟨2 * i + 2, by omega⟩
  vertLength i := s i.rev
  horizSource i := ⟨2 * i + 1, by omega⟩
  horizTarget i := ⟨2 * i, by omega⟩
  horizLength i := s i
  vertUnpaired := 0
  horizUnpaired := Fin.last (2 * m)
  tau := ∑ i, ((s i : ℕ) : ℤ)
  horizTarget_ne_horizSource i j := by simp only [ne_eq, Fin.ext_iff]; omega
  horizSource_ne_horizUnpaired i := by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
  horizTarget_ne_horizUnpaired i := by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega

@[simp]
theorem staircase_basisChange : (staircase R s).basisChange = 1 :=
  (rfl)

@[simp]
theorem staircase_tau : (staircase R s).tau = ∑ i, ((s i : ℕ) : ℤ) :=
  (rfl)

@[simp]
theorem val_staircase_vertSource (i : Fin m) : ((staircase R s).vertSource i : ℕ) = 2 * i + 1 :=
  (rfl)

@[simp]
theorem val_staircase_vertTarget (i : Fin m) : ((staircase R s).vertTarget i : ℕ) = 2 * i + 2 :=
  (rfl)

@[simp]
theorem staircase_vertLength (i : Fin m) : (staircase R s).vertLength i = s i.rev :=
  (rfl)

@[simp]
theorem val_staircase_horizSource (i : Fin m) : ((staircase R s).horizSource i : ℕ) = 2 * i + 1 :=
  (rfl)

@[simp]
theorem val_staircase_horizTarget (i : Fin m) : ((staircase R s).horizTarget i : ℕ) = 2 * i :=
  (rfl)

@[simp]
theorem staircase_horizLength (i : Fin m) : (staircase R s).horizLength i = s i :=
  (rfl)

@[simp]
theorem staircase_vertUnpaired : (staircase R s).vertUnpaired = 0 :=
  (rfl)

@[simp]
theorem staircase_horizUnpaired : (staircase R s).horizUnpaired = Fin.last (2 * m) :=
  (rfl)

/-- The target $`x_{2i}` of a horizontal arrow is never the source $`x_{2j+1}` of a vertical arrow.
-/
private theorem staircase_horizTarget_ne_vertSource (i j : Fin m) :
    (staircase R s).horizTarget i ≠ (staircase R s).vertSource j := by
  simp only [ne_eq, Fin.ext_iff, val_staircase_horizTarget, val_staircase_vertSource]
  omega

/-- The element $`\eta_0 = x_{2m}` is never the source $`x_{2j+1}` of a vertical arrow. -/
private theorem last_ne_staircase_vertSource (j : Fin m) :
    Fin.last (2 * m) ≠ (staircase R s).vertSource j := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_last, val_staircase_vertSource]
  omega

/-- The target $`x_{2i}` of a horizontal arrow is $`\xi_0 = x_0` exactly for the first arrow. -/
private theorem staircase_horizTarget_eq_zero_iff [NeZero m] (i : Fin m) :
    (staircase R s).horizTarget i = 0 ↔ i = 0 := by
  simp only [Fin.ext_iff (a := (staircase R s).horizTarget i), val_staircase_horizTarget,
    Fin.val_zero, Fin.ext_iff (a := i)]
  omega

/-- The vertical arrows of the staircase have positive lengths. -/
theorem staircase_vertLength_pos (i : Fin m) : 0 < (staircase R s).vertLength i :=
  (s i.rev).pos

/-- The horizontal arrows of the staircase have positive lengths. -/
theorem staircase_horizLength_pos (i : Fin m) : 0 < (staircase R s).horizLength i :=
  (s i).pos

/-- The vertical arrows of the staircase have total length $`s_0 + \cdots + s_{m-1}`, as the
horizontal ones do. -/
theorem sum_staircase_vertLength : ∑ i, (staircase R s).vertLength i = ∑ i, (s i : ℕ) := by
  simpa using Equiv.sum_comp Fin.revPerm fun i ↦ (s i : ℕ)

/-- *The complement of a staircase knot is bounded in every framing*: for $`m \ge 1` the elements
$`\xi_0 = x_0` and $`\eta_0 = x_{2m}` differ, so the coefficients of the type $`D` structure
increase a height function, whatever the framing {lean}`n`. -/
theorem isBounded_typeD_staircase [NeZero m] (n : ℤ) : ((staircase R s).typeD n).IsBounded :=
  isBounded_typeD _ n rfl <| .inr <| by
    simpa using (Fin.last_pos' (n := 2 * m)).ne'.symm

/-- The horizontal arrows of the staircase pair off the basis: every generator other than
$`\eta_0 = x_{2m}` is the source $`x_{2i+1}` or the target $`x_{2i}` of exactly one horizontal
arrow. -/
theorem staircase_sumElim_bijective :
    Function.Bijective (Sum.elim (Sum.elim (staircase R s).horizSource
      (staircase R s).horizTarget) fun _ : Unit ↦ (staircase R s).horizUnpaired) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
  rintro ((i | i) | u) ((j | j) | u') h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, val_staircase_horizSource,
      val_staircase_horizTarget, staircase_horizUnpaired, Fin.val_last] at h <;>
    first
    | rfl
    | (congr 2; ext; omega)
    | (have := i.isLt; omega)
    | (have := j.isLt; omega)

end Staircase

/-! ### The right-handed trefoil -/

variable (R : Type*) [CommRing R] in
/-- *The right-handed trefoil*: the arrow data of its knot Floer complex $`CFK^-(T_{2,3})`, the
staircase with the single step length $`1`. Its generators $`a = \xi 0`, $`b = \xi 1` and
$`c = \xi 2` have Alexander gradings $`1`, $`0` and $`-1`, and its differential is
$`\partial b = U a + c`: the vertical arrow $`b \to c` and the horizontal arrow $`b \to a` have
length $`1`, $`\xi_0 = a`, $`\eta_0 = c`, and $`\tau = 1`, the invariant $`\tau` of the right-handed
trefoil. It is reducible, so that the simp lemmas about
{name}`TauCeti.SimplifiedKnotComplex.staircase` apply to it. -/
abbrev rightHandedTrefoil : SimplifiedKnotComplex R (Fin (2 * 1 + 1)) (Fin 1) (Fin 1) :=
  staircase R fun _ ↦ 1

/-! ### The fillings with the solid tori -/

section Field

variable {R : Type*} [Field R] [CharP R 2] {m : ℕ} (s : Fin m → ℕ+)

/-- *Filling a staircase knot complement with $`M_{\infty}` gives the rank of $`\widehat{HF}(S^3)`*:
in every framing {lean}`n`, the homology of $`M_{\infty} \boxtimes N` has rank $`1`. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_staircase (n : ℤ) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero
        (staircase R s) n)) = 1 :=
  finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one _ n (staircase_horizLength_pos R s)
    (staircase_sumElim_bijective R s)

/-- *Large surgeries on a staircase knot.* In every framing $`n > 2g`, for
$`g = s_0 + \cdots + s_{m-1}`, the filling of the complement of the staircase knot with $`M_0` has
homology of rank {lean}`n`; when the staircase is the knot Floer complex of an L-space knot $`K`,
this is the rank of $`\widehat{HF}` of the L-space surgery $`S^3_n(K)`. The matrix of the filling
vanishes. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_gt (n : ℤ)
    (hn : 2 * ∑ i, ((s i : ℕ) : ℤ) < n) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (staircase R s) n)) = n.natAbs := by
  have hD : (staircase R s).surgeryMatrix n = 0 := by
    ext (r | r) (c | c)
    · simp [Matrix.one_apply_ne (staircase_horizTarget_ne_vertSource R s r c)]
    · simp [not_le.2 hn]
    · simp [hn.le, Matrix.one_apply_ne (last_ne_staircase_vertSource R s c)]
    · simp [hn.ne']
  have h := finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (staircase R s) n
    (by simp; omega) (staircase_vertLength_pos R s) (staircase_horizLength_pos R s)
  rw [hD, Matrix.rank_zero, sum_staircase_vertLength] at h
  simp only [staircase_horizLength, staircase_tau] at h
  have hcast : ((∑ i, (s i : ℕ) : ℕ) : ℤ) = ∑ i, ((s i : ℕ) : ℤ) := Nat.cast_sum _ _
  omega

/-- *Small surgeries on a staircase knot.* For $`m \ge 1` and in every framing $`n < 2g`, for
$`g = s_0 + \cdots + s_{m-1}`, the filling of the complement of the staircase knot with $`M_0` has
homology of rank $`4g - 2 - n`; when the staircase is the knot Floer complex of an L-space knot
$`K`, this is the rank of $`\widehat{HF}` of the surgery $`S^3_n(K)`. The matrix of the filling has
the single nonzero entry $`P x_0 x_0 = 1`, from the end of the horizontal chain $`x_1 \to x_0` to
the start of the unstable chain at $`\xi_0 = x_0`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_lt [NeZero m] (n : ℤ)
    (hn : n < 2 * ∑ i, ((s i : ℕ) : ℤ)) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (staircase R s) n)) = (4 * ∑ i, ((s i : ℕ) : ℤ) - 2 - n).natAbs := by
  have hD : (staircase R s).surgeryMatrix n =
      Matrix.vecMulVec (Pi.single (.inl 0) 1) (Pi.single (.inr ()) 1) := by
    ext (r | r) (c | c)
    · simp [Matrix.one_apply_ne (staircase_horizTarget_ne_vertSource R s r c),
        Matrix.vecMulVec_apply]
    · simp [hn.le, Matrix.one_apply, staircase_horizTarget_eq_zero_iff,
        Matrix.vecMulVec_apply, Pi.single_apply]
    · simp [not_le.2 hn, Matrix.vecMulVec_apply]
    · simp [hn.ne, Matrix.vecMulVec_apply]
  have hrank : ((staircase R s).surgeryMatrix n).rank = 1 := by
    rw [hD]
    exact Matrix.rank_vecMulVec_eq_one_of_isUnit (i := .inl 0) (j := .inr ())
      (by simp [Matrix.vecMulVec_apply])
  have hg : 0 < ∑ i, (s i : ℕ) :=
    Finset.sum_pos (fun i _ ↦ (s i).pos) Finset.univ_nonempty
  have h := finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (staircase R s) n
    (by simp; omega) (staircase_vertLength_pos R s) (staircase_horizLength_pos R s)
  rw [hrank, sum_staircase_vertLength] at h
  simp only [staircase_horizLength, staircase_tau] at h
  have hcast : ((∑ i, (s i : ℕ) : ℕ) : ℤ) = ∑ i, ((s i : ℕ) : ℤ) := Nat.cast_sum _ _
  omega

/-- *Surgery on a staircase knot with framing $`2g = 2\tau`.* For $`m \ge 1`, the filling of the
complement of the staircase knot with $`M_0`, through the bounded model, has homology of rank $`2g`,
for $`g = s_0 + \cdots + s_{m-1}`; when the staircase is the knot Floer complex of an L-space knot
$`K`, this is the rank of $`\widehat{HF}` of the L-space surgery $`S^3_{2g}(K)`. The matrix of the
filling has the two nonzero entries $`P x_0 x_0 = 1`, from the end of the horizontal chain
$`x_1 \to x_0` to $`\nu_1`, and $`P x_{2m} x_0 + 1 = 1`, from $`\nu_0` to $`\nu_1`, and rank one. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_staircase [NeZero m] :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero
        (staircase R s))) = 2 * ∑ i, (s i : ℕ) := by
  set D := (staircase R s).surgeryMatrix (2 * (staircase R s).tau)
  have hD : D = Matrix.vecMulVec (Pi.single (.inl 0) 1 + Pi.single (.inr ()) 1)
      (Pi.single (.inr ()) 1) := by
    ext (r | r) (c | c)
    · simp [D, Matrix.one_apply_ne (staircase_horizTarget_ne_vertSource R s r c),
        Matrix.vecMulVec_apply]
    · simp [D, Matrix.one_apply, staircase_horizTarget_eq_zero_iff,
        Matrix.vecMulVec_apply, Pi.single_apply]
    · simp [D, Matrix.one_apply_ne (last_ne_staircase_vertSource R s c),
        Matrix.vecMulVec_apply]
    · simp [D, Matrix.one_apply_ne (Fin.last_pos' (n := 2 * m)).ne',
        Matrix.vecMulVec_apply]
  have hrank : D.rank = 1 := by
    rw [hD]
    exact Matrix.rank_vecMulVec_eq_one_of_isUnit (i := .inr ()) (j := .inr ())
      (by simp [Matrix.vecMulVec_apply])
  have h := finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank (staircase R s)
    (staircase_vertLength_pos R s) (staircase_horizLength_pos R s)
  rw [hrank, sum_staircase_vertLength] at h
  simp only [staircase_horizLength] at h
  omega

variable (R) in
/-- *Large surgeries on the right-handed trefoil.* In every framing $`n > 2`, the filling of the
complement of the right-handed trefoil with $`M_0` has homology of rank {lean}`n`, the rank of
$`\widehat{HF}` of the surgery $`S^3_n(T_{2,3})`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt (n : ℤ)
    (hn : 2 < n) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (rightHandedTrefoil R) n)) = n.natAbs :=
  finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_gt _ n (by simpa using hn)

variable (R) in
/-- *Small surgeries on the right-handed trefoil.* In every framing $`n < 2`, the filling of the
complement of the right-handed trefoil with $`M_0` has homology of rank $`2 - n`, the rank of
$`\widehat{HF}` of the surgery $`S^3_n(T_{2,3})`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two (n : ℤ)
    (hn : n < 2) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (rightHandedTrefoil R) n)) = (2 - n).natAbs := by
  simpa using finrank_homology_torusRho₂Rho₁TypeA_typeD_staircase_of_lt (R := R)
    (fun _ : Fin 1 ↦ 1) n (by simpa using hn)

variable (R) in
/-- *Surgery on the right-handed trefoil with framing $`2 = 2\tau`.* The filling of the complement
of the right-handed trefoil with $`M_0`, through the bounded model, has homology of rank $`2`, the
rank of $`\widehat{HF}` of the surgery $`S^3_2(T_{2,3})`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_rightHandedTrefoil :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero
        (rightHandedTrefoil R))) = 2 := by
  simpa using finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_staircase (R := R)
    fun _ : Fin 1 ↦ 1

end Field

end SimplifiedKnotComplex

end TauCeti
