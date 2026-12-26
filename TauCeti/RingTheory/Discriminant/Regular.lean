/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.Semisimple.Trace.Form
public import TauCeti.RingTheory.Trace.Regular.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular discriminant of a possibly noncommutative algebra

Let $`S` be an algebra over a commutative ring $`R`, not necessarily commutative. The *regular
discriminant* of a finite family $`b` in $`S` is the Gram determinant
$`\det(tr(L_{b(i) \cdot b(j)}))` of the regular trace form {name}`Algebra.regularTraceForm` of $`R`
and $`S`, where $`tr (L_x)` is the trace over $`R` of left multiplication by $`x` on all of $`S`. It
is not the reduced trace of a central simple algebra: for $`S = \mathbb{Q}` the regular trace of
$`1` is $`1`, and for $`S = M_n(\mathbb{Q})` it is $`n^2`. For commutative $`S` the regular
discriminant is Mathlib's {name}`Algebra.discr`.

The regular discriminant of a $`\mathbb{Z}`-basis of an order $`O` in a finite-dimensional division
algebra over $`\mathbb{Q}` is the invariant in Masser and Wüstholz's class-index bound: every full
$`O`-stable lattice in $`D^e` contains a copy of $`O^e` whose index is bounded in terms of
$`|\operatorname{disc} O|`. This file establishes what that bound uses about it. The discriminant
does not depend on the choice of $`\mathbb{Z}`-basis; passing to a subring of finite index $`I`
multiplies it by $`I^2`; its image in $`\mathbb{Q}` is the regular discriminant over $`\mathbb{Q}`
of the same family, the trace being taken on the whole rational algebra; and it is nonzero when that
rational algebra is semisimple, for instance a division algebra. Semisimplicity cannot be dropped:
in $`\mathbb{Z}[\varepsilon] = \mathbb{Z}[X] / (X^2)` with basis $`1, \varepsilon` the regular trace
form has Gram matrix $`\operatorname{diag}(2, 0)`, so the discriminant vanishes. Its sign is not
fixed: $`\mathbb{Z}[i]` with basis $`1, i` has regular discriminant $`-4`.

## Main definitions

* {forward}`Algebra.regularDiscr` over $`R` of $`b`: the determinant of the matrix
  $`tr(L_{b(i) \cdot b(j)})` of regular traces, for a finite family $`b` in $`S`.

## Main results

* {forward}`Algebra.regularDiscr_eq_discr`: for commutative $`S` it is {name}`Algebra.discr` over
  $`R` of $`b`.
* {forward}`Algebra.regularDiscr_of_matrix_vecMul`: replacing $`b` by the combinations $`b P` (the
  row vector $`b` times the matrix $`P`) multiplies the regular discriminant by $`\det P^2`.
* {forward}`Algebra.regularDiscr_eq_regularDiscr`: two $`\mathbb{Z}`-bases have the same regular
  discriminant.
* {forward}`Algebra.regularDiscr_eq_det_toMatrix_comp_sq_mul`: along an injective algebra map $`f`,
  the regular discriminant of a basis $`b'` is $`\det(\operatorname{toMatrix}_b(f \circ b'))^2`
  times that of $`b`.
* {forward}`Subring.regularDiscr_eq_relIndex_sq_mul`: if $`O' \le O` are subrings with
  $`\mathbb{Z}`-bases of the same size, the regular discriminant of $`O'` is $`[O : O']^2` times
  that of $`O`.
* {forward}`Algebra.regularDiscr_baseChange`: the regular discriminant of the family
  $`1 \otimes b i` in $`A \otimes_{R} S` is the image of that of $`b`, for $`S` finite free over
  $`R`.
* {forward}`Algebra.algebraMap_regularDiscr`: if $`S` is a finite free $`R`-algebra embedded in an
  algebra $`E` over the fraction field $`K` of $`R` so as to span it, the regular discriminant of a
  family in $`S` maps to its regular discriminant in $`E` over $`K`.
* {forward}`Algebra.regularDiscr_ne_zero`: in that situation, if $`K` has characteristic zero and
  $`E` is semisimple, the regular discriminant of every $`R`-basis of $`S` is nonzero.

## References

* D. W. Masser and G. Wüstholz, _Factorization estimates for abelian varieties_, Publ. Math.
  IHÉS 81 (1995), §2, where the regular-trace discriminant of an order enters the class-index
  lemma.

The basis-change results follow Mathlib's {name}`Algebra.discr_of_matrix_vecMul` and
{name}`Algebra.discr_eq_discr` for commutative algebras.
-/

public section

open LinearMap Matrix Module Submodule

namespace Algebra

section Basic

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The *regular discriminant* of a finite family {lean}`b` in an {lean}`R`-algebra {lean}`S`, which
need not be commutative: the determinant of the matrix $`tr(L_{b(i) \cdot b(j)})` of the regular
trace form, where $`tr (L_x)` is the trace over {lean}`R` of left multiplication by $`x` on
{lean}`S`. For commutative {lean}`S` this is {name}`Algebra.discr` over $`R` of $`b`
({forward}`Algebra.regularDiscr_eq_discr`). -/
noncomputable def regularDiscr (b : ι → S) : R :=
  (Matrix.of fun i j => regularTraceForm R S (b i) (b j)).det

theorem regularDiscr_def (b : ι → S) :
    regularDiscr R b = (Matrix.of fun i j => regularTraceForm R S (b i) (b j)).det :=
  (rfl)

/-- The regular discriminant of a basis is the determinant of the matrix of the regular trace form
in that basis. -/
theorem regularDiscr_eq_det_toMatrix_regularTraceForm (b : Basis ι R S) :
    regularDiscr R b = (BilinForm.toMatrix b (regularTraceForm R S)).det := by
  rw [regularDiscr_def]
  congr 1
  exact Matrix.ext fun i j => by rw [of_apply, BilinForm.toMatrix_apply]

/-- For a commutative algebra the regular discriminant is Mathlib's discriminant. -/
theorem regularDiscr_eq_discr {S : Type*} [CommRing S] [Algebra R S] (b : ι → S) :
    regularDiscr R b = discr R b := by
  rw [regularDiscr_def, discr_def, regularTraceForm_eq_traceForm, traceMatrix]

variable {R}

/-- Reindexing a family does not change its regular discriminant. -/
@[simp]
theorem regularDiscr_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : ι → S)
    (e : ι ≃ ι') : regularDiscr R (b ∘ e.symm) = regularDiscr R b := by
  rw [regularDiscr_def, regularDiscr_def, ← det_reindex_self e]
  exact congrArg det (Matrix.ext fun i j => by simp)

/-- Replacing a family {lean}`b` by the combinations $`b P` (the row vector $`b` times the matrix
$`P`), with {lean}`P` a matrix over {lean}`R`, multiplies the regular discriminant by
{lean}`det P ^ 2`. -/
theorem regularDiscr_of_matrix_vecMul (b : ι → S) (P : Matrix ι ι R) :
    regularDiscr R (b ᵥ* P.map (algebraMap R S)) = P.det ^ 2 * regularDiscr R b := by
  have hcol (j : ι) : (b ᵥ* P.map (algebraMap R S)) j = ∑ i, P i j • b i := by
    simp [vecMul, dotProduct, Algebra.smul_def, Algebra.commutes]
  have hgram : (Matrix.of fun i j => regularTraceForm R S ((b ᵥ* P.map (algebraMap R S)) i)
      ((b ᵥ* P.map (algebraMap R S)) j)) =
      Pᵀ * (Matrix.of fun i j => regularTraceForm R S (b i) (b j)) * P := by
    refine Matrix.ext fun i j => ?_
    simp only [hcol, of_apply, Matrix.mul_apply, transpose_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [regularDiscr_def, hgram, det_mul, det_mul, det_transpose, regularDiscr_def]
  ring

/-- The regular discriminant of a family {lean}`v` is {lean}`det (b.toMatrix v) ^ 2` times that of a
basis {lean}`b`.
-/
theorem regularDiscr_eq_det_toMatrix_sq_mul (b : Basis ι R S) (v : ι → S) :
    regularDiscr R v = (b.toMatrix v).det ^ 2 * regularDiscr R b := by
  rw [← regularDiscr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]

/-- *Two $`\mathbb{Z}`-bases have the same regular discriminant.* -/
theorem regularDiscr_eq_regularDiscr (b b' : Basis ι ℤ S) :
    regularDiscr ℤ b = regularDiscr ℤ b' := by
  have hu : IsUnit (b'.toMatrix b).det := by
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b b']
    exact LinearEquiv.isUnit_det (LinearEquiv.refl ℤ S) b b'
  rw [regularDiscr_eq_det_toMatrix_sq_mul b', Int.isUnit_sq hu, one_mul]

section AlgHom

variable {S' : Type*} [Ring S'] [Algebra R S']

/-- The regular discriminant of a basis {lean}`b'` of {lean}`S'` is
{lean}`det (b.toMatrix (f ∘ b')) ^ 2` times that of a basis {lean}`b` of {lean}`S`, for an injective
algebra map $`f : S' \to S`. -/
theorem regularDiscr_eq_det_toMatrix_comp_sq_mul (f : S' →ₐ[R] S) (hf : Function.Injective f)
    (b' : Basis ι R S') (b : Basis ι R S) :
    regularDiscr R b' = (b.toMatrix (f ∘ b')).det ^ 2 * regularDiscr R b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have := Free.of_basis b
  have := Free.of_basis b'
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis b'
  have hrank : finrank R S' = finrank R S := by
    rw [finrank_eq_card_basis b', finrank_eq_card_basis b]
  rw [← regularDiscr_eq_det_toMatrix_sq_mul, regularDiscr_def, regularDiscr_def]
  simp [regularTraceForm_algHom_apply f hf hrank]

end AlgHom

end Basic

section BaseChange

variable {R : Type*} (A : Type*) {S : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring S]
  [Algebra R S] [Module.Free R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped _root_.TensorProduct in
/-- *The regular discriminant commutes with base change.* For {lean}`S` finite free over {lean}`R`
and a commutative {lean}`R`-algebra {lean}`A`, the regular discriminant over {lean}`A` of the family
$`1 \otimes b i` in $`A \otimes_{R} S` is the image of the regular discriminant of {lean}`b`. -/
theorem regularDiscr_baseChange (b : ι → S) :
    regularDiscr A (fun i ↦ (1 : A) ⊗ₜ[R] b i) = algebraMap R A (regularDiscr R b) := by
  rw [regularDiscr_def, regularDiscr_def, RingHom.map_det]
  congr 1
  ext i j
  simp [-regularTraceForm_apply, Algebra.algebraMap_eq_smul_one]

end BaseChange

section FractionRing

variable {R K S E : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring S] [Algebra R S] [Ring E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the situation of {name}`Algebra.algebraMap_regularTraceForm`, the regular discriminant over
{lean}`R` of a family in {lean}`S` maps to the regular discriminant over {lean}`K` of its image in
{lean}`E`. -/
theorem algebraMap_regularDiscr [Module.Free R S] [Module.Finite R S] (f : S →ₐ[R] E)
    (hf : Function.Injective f) (hspan : span K (Set.range f) = ⊤) (b : ι → S) :
    algebraMap R K (regularDiscr R b) = regularDiscr K (f ∘ b) := by
  rw [regularDiscr_def, regularDiscr_def, RingHom.map_det]
  congr 1
  ext i j
  simp [-regularTraceForm_apply, algebraMap_regularTraceForm f hf hspan]

/-- *The regular discriminant of an order in a semisimple algebra is nonzero.* Let {lean}`S` be an
{lean}`R`-algebra with a finite basis {lean}`b`, embedded by an injective algebra map {lean}`f` in
an algebra {lean}`E` over the fraction field {lean}`K` of {lean}`R` so that its image spans
{lean}`E`. If {lean}`K` has characteristic zero and {lean}`E` is semisimple, then the regular
discriminant of {lean}`b` is nonzero. This applies to an order in a finite-dimensional division
algebra over $`\mathbb{Q}`. -/
theorem regularDiscr_ne_zero [CharZero K] [IsSemisimpleRing E] (f : S →ₐ[R] E)
    (hf : Function.Injective f) (hspan : span K (Set.range f) = ⊤) (b : Basis ι R S) :
    regularDiscr R b ≠ 0 := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hf' : Function.Injective f.toLinearMap := by simpa using hf
  have hspan' : span K (Set.range f.toLinearMap) = ⊤ := by simpa using hspan
  let bK := b.ofFractionRingOfSpan f.toLinearMap hf' hspan'
  have := Module.Finite.of_basis bK
  have hK : regularDiscr K (f ∘ b) ≠ 0 := by
    have hb : f ∘ b = bK := funext fun i => by simp [bK]
    rw [hb, regularDiscr_eq_det_toMatrix_regularTraceForm,
      ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact TauCeti.nondegenerate_regularTraceForm
  rw [← algebraMap_regularDiscr f hf hspan] at hK
  exact fun h => hK (by rw [h, map_zero])

end FractionRing

end Algebra

namespace Subring

variable {D : Type*} [Ring D] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The regular discriminant of a subring of finite index.* If $`O' \le O` are subrings of a ring
with $`\mathbb{Z}`-bases of the same size, the regular discriminant of {lean}`O'` is $`[O : O']^2`
times that of {lean}`O`. -/
theorem regularDiscr_eq_relIndex_sq_mul {O' O : Subring D} (h : O' ≤ O) (b' : Basis ι ℤ O')
    (b : Basis ι ℤ O) :
    Algebra.regularDiscr ℤ b' =
      (O'.toAddSubgroup.relIndex O.toAddSubgroup : ℤ) ^ 2 * Algebra.regularDiscr ℤ b := by
  let f : O' →ₐ[ℤ] O := (Subring.inclusion h).toIntAlgHom
  have hidx : O'.toAddSubgroup.relIndex O.toAddSubgroup = (b.toMatrix (f ∘ b')).det.natAbs := by
    -- `b'` and `b` are passed as bases of the `ℤ`-submodules `O'.toAddSubgroup.toIntSubmodule`
    -- and `O.toAddSubgroup.toIntSubmodule`, which are `O'` and `O` up to definitional unfolding
    rw [AddSubgroup.relIndex_eq_natAbs_det _ _ h b' b]
    exact congrArg Int.natAbs (b.det_apply (f ∘ b'))
  rw [Algebra.regularDiscr_eq_det_toMatrix_comp_sq_mul f (Subring.inclusion_injective h) b' b,
    hidx, Int.natCast_natAbs, sq_abs]

end Subring
