/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Grading
public import TauCeti.RepresentationTheory.KLR.DividedPower.Grading
public import TauCeti.RingTheory.Idempotents.DirectPower
public import TauCeti.RingTheory.Idempotents.Corner.Commuting

import TauCeti.RingTheory.GradedAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded divided-power restriction of cyclotomic modules

Fix a content $`\beta`, a colour $`i` and $`m : \mathbb{N}`. In the fixed-content cyclotomic
quotient $`R^{\Lambda}(\beta + m\alpha_i)`, the divided-power block idempotent
$`e(\beta, i^m) = \iota(e(\beta) \otimes e(i^m))` places the divided-power idempotent of the
nilHecke algebra on the last $`m` strands. It has degree zero, for all parameters. Graded
restriction along $`m\alpha_i` cuts by $`e(\beta, m\alpha_i) = \iota(e(\beta) \otimes e(i^m))`
instead.

The graded divided-power functor $`E_i^m` sends a graded $`R^{\Lambda}(\beta + m\alpha_i)`-module
$`M` to the graded $`R^{\Lambda}(\beta)`-module $`e(\beta, i^m)M`, shifted by
$`d_im(1 - \langle h_i, \Lambda - \beta\rangle) + d_im(m-1)/2`. The first summand is $`m` times the
shift of $`E_i` at $`\beta`; the second, $`d_i \cdot \binom{m}{2}`, is half of the extra shift
$`d_im(m-1)` of the $`m`-fold composite below, and it centres the shifts of the decomposition so
that they are the exponents of $`[m]_i!`.

The shift of the $`m`-fold composite of $`E_i`, applied at $`\beta + (m - 1)\alpha_i`, …, $`\beta`,
is
$`\sum_t d_i(1 - \langle h_i, \Lambda - \beta\rangle + 2t) = d_im(1 - \langle h_i, \Lambda - \beta\rangle) + d_im(m-1)`.
With this shift, graded restriction along $`m\alpha_i` decomposes into $`[m]_i!` shifted copies of
$`E_i^mM`:

$`(e(\beta, m\alpha_i)M)\langle d_im(1 - \langle h_i, \Lambda - \beta\rangle) + d_im(m-1)\rangle \cong \bigoplus_a (E_i^mM)\langle d_i(2|a| - m(m-1)/2)\rangle`,

the sum over the Artin exponents $`a`. The shifts $`d_i(2|a| - m(m-1)/2)` are the exponents of the
quantum factorial $`[m]_i!` in $`q` after substituting $`q_i = q^{d_i}`. Once the $`m`-fold
composite $`E_i^m` is identified with graded restriction along $`m\alpha_i` (done in
{module -checked}`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite`), this gives
$`E_i^m \cong E_i^{m^{\oplus[m]_i!}}` on modules. The isomorphism is given by fixed elements of
$`R(m\alpha_i)` on the last $`m` strands, the same for every module, so it commutes with all module
maps. It is obtained from the homogeneous splitting of $`e(i^m)` into divided powers
({name}`TauCeti.KLR.QuiverHeckeAlgebra.exists_mul_eq_ite_and_sum_mul_eq_e_and_mem_gradedPiece`).

Everything holds over every commutative coefficient ring and for all parameters; the grading of
the cyclotomic quotient is used throughout, and it is a grading of the algebra when the parameters
are homogeneous. Identifying the $`m`-fold composite of the functors $`E_i` with graded restriction
along $`m\alpha_i` is not done here.

## Main definitions

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.dividedPowerConcatIdempotent`: the idempotent
  $`e(\beta, i^m)`.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.dividedPowerInitialBlockMap`: the action of
  $`R^{\Lambda}(\beta)` on modules cut out by $`e(\beta, i^m)`.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedDividedPowerRestriction`: the graded
  functor $`E_i^m`.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.dividedPowerRestriction`: its ungraded
  counterpart.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedDividedPowerRestrictionLinearEquiv`:
  before the normalizing shift, $`E_i^mM` is the corner of $`M` at the divided-power projection of
  $`R^{\Lambda}(\beta + m\alpha_i)`, restricted along the induction map.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedDividedPowerRestrictionCompToModuleCatIso`:
  forgetting gradings, $`E_i^m` is the ungraded functor.

## Main results

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedDividedPowerRestriction_map_exact`:
  $`E_i^m` is exact, over every commutative coefficient ring.

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_iso_directSumObj_gradedDividedPowerRestriction`:
  graded restriction along $`m\alpha_i`, with the shift of $`E_i^m`, is
  $`\bigoplus_a (E_i^mM)\langle d_i(2|a| - m(m-1)/2)\rangle`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the divided-power functors and their shifts.
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  §2.2, for the divided-power idempotents and the decomposition $`P(i^m) \cong P(i^m)^{\oplus[m]!}`.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Pointwise

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-! ### The divided-power block idempotent -/

/-- The divided-power block idempotent $`e(\beta, i^m) = \iota(e(\beta) \otimes e(i^m))`: the
content projection $`e(\beta)` on the first strands times the divided-power idempotent on the last
{lean}`(Finsupp.single i m).degree = m` strands. -/
def dividedPowerConcatIdempotent :
    CyclotomicQuiverHeckeAlgebra P (β.degree + (Finsupp.single i m).degree) Λ :=
  initialBlockMap P Λ β.degree (β.degree + (Finsupp.single i m).degree) (by omega)
      (mkAlgHom (contentIdempotent β)) *
    finalBlockMap P Λ β.degree (Finsupp.single i m).degree
      (dividedPowerIdempotent P (Finsupp.single i m).degree i)

/-- $`e(\beta, i^m)` is the concatenation of $`e(\beta)` and $`e(i^m)`. -/
theorem dividedPowerConcatIdempotent_eq_concat :
    dividedPowerConcatIdempotent P Λ β i m =
      concat P Λ β.degree (Finsupp.single i m).degree (mkAlgHom (contentIdempotent β) ⊗ₜ[k]
        dividedPowerIdempotent P (Finsupp.single i m).degree i) :=
  (concat_tmul _ _ _ _).symm

/-- $`e(\beta, i^m)` is idempotent. -/
theorem isIdempotentElem_dividedPowerConcatIdempotent :
    IsIdempotentElem (dividedPowerConcatIdempotent P Λ β i m) :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent β).map
      (initialBlockMap P Λ β.degree _ (by omega))).mul_of_commute
    (commute_initialBlockMap_finalBlockMap P Λ _ _ _ _)
    ((isIdempotentElem_dividedPowerIdempotent P _ i).map (finalBlockMap P Λ _ _))

/-- $`e(\beta, i^m)` has degree zero, for all parameters. -/
theorem dividedPowerConcatIdempotent_mem_gradedPiece :
    dividedPowerConcatIdempotent P Λ β i m ∈
      gradedPiece P (β.degree + (Finsupp.single i m).degree) Λ 0 := by
  rw [dividedPowerConcatIdempotent_eq_concat, ← add_zero (0 : ℤ)]
  exact concat_tmul_mem_gradedPiece (mkAlgHom_contentIdempotent_mem_gradedPiece P Λ β)
    (dividedPowerIdempotent_mem_gradedPiece P _ i)

/-- Placing $`R^{\Lambda}(\beta)` on the first strands, cut by $`e(i^m)` on the last ones: the
unital action of $`R^{\Lambda}(\beta)` on modules cut out by $`e(\beta, i^m)`. -/
def dividedPowerInitialBlockMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent β).cornerAlgHomMul
    ((isIdempotentElem_dividedPowerIdempotent P _ i).map (finalBlockMap P Λ β.degree _))
    (initialBlockMap P Λ β.degree _ (by omega))
    (fun x => commute_initialBlockMap_finalBlockMap P Λ _ _ x _)

/-- The divided-power block map sends {lean}`x` to the concatenation $`\iota(x \otimes e(i^m))`. -/
@[simp]
theorem val_dividedPowerInitialBlockMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (dividedPowerInitialBlockMap P Λ β i m x).val =
      concat P Λ β.degree (Finsupp.single i m).degree
        (x.val ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i) := by
  rw [concat_tmul]
  exact IsIdempotentElem.val_cornerAlgHomMul_apply _ _ _ _ x

/-- The divided-power block map preserves degrees, for all parameters. -/
theorem dividedPowerInitialBlockMap_mem_grading {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner} (hx : x ∈ contentGradedPiece P Λ β d) :
    dividedPowerInitialBlockMap P Λ β i m x ∈
      (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).grading
        (gradedPiece P (β.degree + (Finsupp.single i m).degree) Λ) d := by
  rw [IsIdempotentElem.mem_grading_iff, val_dividedPowerInitialBlockMap_apply, ← add_zero d]
  exact concat_tmul_mem_gradedPiece ((mem_contentGradedPiece_iff P Λ β d x).1 hx)
    (dividedPowerIdempotent_mem_gradedPiece P _ i)

/-- The divided-power projection inside the fixed-content cyclotomic algebra. -/
def contentDividedPowerConcatIdempotent :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
    (dividedPowerConcatIdempotent P Λ β i m)

/-- The divided-power projection of the content corner is the central compression of the
ambient divided-power projection. -/
theorem compressAlgHom_dividedPowerConcatIdempotent :
    (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
      (dividedPowerConcatIdempotent P Λ β i m) = contentDividedPowerConcatIdempotent P Λ β i m :=
  (rfl)

/-- The projection in the content corner has the original divided-power projection as its
ambient value: compression does not discard any part of it. -/
@[simp]
theorem val_contentDividedPowerConcatIdempotent :
    (contentDividedPowerConcatIdempotent P Λ β i m).val =
      dividedPowerConcatIdempotent P Λ β i m := by
  have hblock : concatIdempotent P Λ β.degree (Finsupp.single i m).degree β
      (Finsupp.single i m) * dividedPowerConcatIdempotent P Λ β i m =
        dividedPowerConcatIdempotent P Λ β i m := by
    rw [concatIdempotent_eq_concat, dividedPowerConcatIdempotent_eq_concat,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      (isIdempotentElem_mkAlgHom_contentIdempotent β).eq,
      QuiverHeckeAlgebra.contentIdempotent_single_of_eq i (Finsupp.degree_single i m).symm,
      QuiverHeckeAlgebra.e_mul_dividedPowerIdempotent]
  rw [contentDividedPowerConcatIdempotent, IsIdempotentElem.val_compressAlgHom]
  calc
    _ = mkAlgHom (QuiverHeckeAlgebra.contentIdempotent (β + Finsupp.single i m)) *
        (concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) *
          dividedPowerConcatIdempotent P Λ β i m) := by rw [hblock]
    _ = dividedPowerConcatIdempotent P Λ β i m := by
      rw [← mul_assoc, mkAlgHom_contentIdempotent_mul_concatIdempotent, hblock]

/-- Central compression preserves idempotency of the divided-power projection. -/
theorem isIdempotentElem_contentDividedPowerConcatIdempotent :
    IsIdempotentElem (contentDividedPowerConcatIdempotent P Λ β i m) :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).map
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))

/-- The divided-power projection has degree zero inside its content block. -/
theorem contentDividedPowerConcatIdempotent_mem_contentGradedPiece :
    contentDividedPowerConcatIdempotent P Λ β i m ∈
      contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
        (β + Finsupp.single i m) 0 :=
  compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _
    (dividedPowerConcatIdempotent_mem_gradedPiece P Λ β i m)

/-- The initial-block action with target the divided-power corner of
$`R^{\Lambda}(\beta + m\alpha_i)`. -/
def contentDividedPowerInductionMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).Corner :=
  ((isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).cornerAlgHom
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
    (compressAlgHom_dividedPowerConcatIdempotent P Λ β i m)).comp
      (dividedPowerInitialBlockMap P Λ β i m)

/-- Initial-block scalars in the nested corner are their central compressions. -/
@[simp]
theorem val_contentDividedPowerInductionMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (contentDividedPowerInductionMap P Λ β i m x).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerInitialBlockMap P Λ β i m x).val :=
  IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ _

/-- The scalar map for divided-power induction preserves degrees. -/
theorem contentDividedPowerInductionMap_mem_grading {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (hx : x ∈ contentGradedPiece P Λ β d) :
    contentDividedPowerInductionMap P Λ β i m x ∈
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).grading
        (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
          (β + Finsupp.single i m)) d :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).cornerAlgHom_mem_grading
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
    (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)
    (compressAlgHom_dividedPowerConcatIdempotent P Λ β i m)
    (dividedPowerInitialBlockMap_mem_grading P Λ β i m hx)

/-! ### The graded functor $`E_i^m` -/

/-- *The graded divided-power functor $`E_i^m`*, from graded
$`R^{\Lambda}(\beta + m\alpha_i)`-modules to graded $`R^{\Lambda}(\beta)`-modules: the piece
$`e(\beta, i^m)M` with the action of $`R^{\Lambda}(\beta)` on the first strands, shifted by
$`d_im(1 - \langle h_i, \Lambda - \beta\rangle) + d_im(m-1)/2`. This is the normalization of
Kang–Kashiwara §6 in which $`E_i^m \cong E_i^{m^{\oplus[m]_i!}}`. -/
def gradedDividedPowerRestriction :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
      (β + Finsupp.single i m)) ⥤ GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) :=
  restrictScalars
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
      (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha) ⋙
    (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).gradedCornerFunctor
      (dividedPowerConcatIdempotent_mem_gradedPiece P Λ β i m) ⋙
    restrictScalars (dividedPowerInitialBlockMap P Λ β i m)
      (fun _ _ ha ↦ dividedPowerInitialBlockMap_mem_grading P Λ β i m ha) ⋙
    shiftFunctor ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + m.choose 2))

variable (M : GradedModuleCat.{v} (contentGradedPiece P Λ
  (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)))

/-- Divided-power restriction preserves finiteness over the coefficient ring. -/
instance [Module.Finite k M] :
    Module.Finite k ((gradedDividedPowerRestriction P Λ β i m).obj M) := by
  let N := (restrictScalars
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
    (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)).obj M
  -- Restricting scalars and shifting preserve the underlying k-module; the corner
  -- carrier is definitionally the image of multiplication by the divided-power idempotent.
  exact inferInstanceAs (Module.Finite k
    ↥(dividedPowerConcatIdempotent P Λ β i m • (⊤ : Submodule k N)))

/-- The additive inclusion of $`E_i^mM` into {lean}`M`. -/
def gradedDividedPowerRestrictionInclusion : (gradedDividedPowerRestriction P Λ β i m).obj M →+ M
    where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of $`E_i^mM` is injective. -/
theorem gradedDividedPowerRestrictionInclusion_injective :
    Function.Injective (gradedDividedPowerRestrictionInclusion P Λ β i m M) :=
  Subtype.val_injective

/-- Elements of $`E_i^mM` are determined by their inclusion. -/
@[ext]
theorem gradedDividedPowerRestriction_ext {x y : (gradedDividedPowerRestriction P Λ β i m).obj M}
    (h : gradedDividedPowerRestrictionInclusion P Λ β i m M x =
      gradedDividedPowerRestrictionInclusion P Λ β i m M y) : x = y :=
  gradedDividedPowerRestrictionInclusion_injective P Λ β i m M h

/-- Generic corner change of scalars along the central compression, for the divided-power
projection. -/
private abbrev dividedPowerCornerRestrictScalarsIso :=
  IsIdempotentElem.gradedCornerRestrictScalarsIso
    (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m)
    (dividedPowerConcatIdempotent_mem_gradedPiece P Λ β i m)
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
    (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)
    (compressAlgHom_dividedPowerConcatIdempotent P Λ β i m)

/-- Before normalization, $`E_i^mM` is the corner of {lean}`M` at the divided-power projection of
the fixed-content algebra, restricted along the induction map. Both sides have the same vectors. -/
def gradedDividedPowerRestrictionLinearEquiv :
    (restrictScalars (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).obj
      ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerObj
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) M) ≃ₗ[
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      (gradedDividedPowerRestriction P Λ β i m).obj M :=
  (toModuleCat.mapIso ((restrictScalars (dividedPowerInitialBlockMap P Λ β i m)
    (fun _ _ ha ↦ dividedPowerInitialBlockMap_mem_grading P Λ β i m ha)).mapIso
      ((dividedPowerCornerRestrictScalarsIso P Λ β i m).app M).symm)).toLinearEquiv

/-- The comparison with the divided-power corner keeps ambient vectors. -/
@[simp]
theorem gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv
    (x) : gradedDividedPowerRestrictionInclusion P Λ β i m M
      (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M x) = x.val := by
  -- The comparison is the inverse component of the generic corner change of scalars.
  change (((dividedPowerCornerRestrictScalarsIso P Λ β i m).inv.app M).hom x).val = x.val
  rw [dividedPowerCornerRestrictScalarsIso,
    IsIdempotentElem.gradedCornerRestrictScalarsIso_inv_app_hom]
  exact IsIdempotentElem.coe_gradedCornerRestrictScalarsLinearEquiv_symm_apply _ _ _ _ _ _ M x

/-- The inverse comparison with the divided-power corner keeps ambient vectors. -/
@[simp]
theorem coe_gradedDividedPowerRestrictionLinearEquiv_symm_apply
    (y : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    ((gradedDividedPowerRestrictionLinearEquiv P Λ β i m M).symm y).val =
      gradedDividedPowerRestrictionInclusion P Λ β i m M y := by
  -- The inverse comparison is the forward component of the generic corner change of scalars.
  change (((dividedPowerCornerRestrictScalarsIso P Λ β i m).hom.app M).hom y).val = y.val
  rw [dividedPowerCornerRestrictScalarsIso,
    IsIdempotentElem.gradedCornerRestrictScalarsIso_hom_app_hom]
  exact IsIdempotentElem.coe_gradedCornerRestrictScalarsLinearEquiv_apply _ _ _ _ _ _ M y

/-- The inclusion of a vector of $`E_i^mM` is fixed by $`e(\beta, i^m)`. -/
@[simp]
theorem dividedPowerConcatIdempotent_smul_gradedDividedPowerRestrictionInclusion
    (y : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
      (dividedPowerConcatIdempotent P Λ β i m) •
        gradedDividedPowerRestrictionInclusion P Λ β i m M y =
      gradedDividedPowerRestrictionInclusion P Λ β i m M y :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).smul_eq_self_of_mem_smul_top
    y.property

/-- Construct an element of $`E_i^mM` from a vector of {lean}`M` fixed by $`e(\beta, i^m)`. -/
def gradedDividedPowerRestrictionMk (x : M)
    (hx : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
      (dividedPowerConcatIdempotent P Λ β i m) • x = x) :
    (gradedDividedPowerRestriction P Λ β i m).obj M :=
  ⟨x, (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).mem_smul_top_iff_smul_eq_self.2
    hx⟩

/-- Including a constructed element of $`E_i^mM` recovers the original vector. -/
@[simp]
theorem gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk (x : M) (hx) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M
      (gradedDividedPowerRestrictionMk P Λ β i m M x hx) = x :=
  (rfl)

/-- The vectors of {lean}`M` fixed by $`e(\beta, i^m)` are exactly those in $`E_i^mM`. -/
@[simp]
theorem exists_gradedDividedPowerRestrictionInclusion_eq_iff (x : M) :
    (∃ y, gradedDividedPowerRestrictionInclusion P Λ β i m M y = x) ↔
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerConcatIdempotent P Λ β i m) • x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸
    dividedPowerConcatIdempotent_smul_gradedDividedPowerRestrictionInclusion P Λ β i m M y,
    fun hx ↦ ⟨gradedDividedPowerRestrictionMk P Λ β i m M x hx,
      gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M x hx⟩⟩

/-- The degree-{lean}`p` piece of $`E_i^mM` is the divided-power piece of {lean}`M` in the shifted
degree. -/
@[simp]
theorem mem_gradedDividedPowerRestriction_obj_piece_iff {p : ℤ}
    (x : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    x ∈ ((gradedDividedPowerRestriction P Λ β i m).obj M).grading.piece p ↔
      gradedDividedPowerRestrictionInclusion P Λ β i m M x ∈ M.grading.piece
        (p - (A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + m.choose 2)) :=
  (mem_shiftObj_piece_iff _ _ _ _).trans
    (IsIdempotentElem.mem_gradedCornerObj_piece_iff
      (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m)
      (dividedPowerConcatIdempotent_mem_gradedPiece P Λ β i m) _)

/-- $`R^{\Lambda}(\beta)` acts on $`E_i^mM` through the divided-power block map and the
total-content compression. -/
@[simp]
theorem gradedDividedPowerRestrictionInclusion_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M (a • x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerInitialBlockMap P Λ β i m a).val •
          gradedDividedPowerRestrictionInclusion P Λ β i m M x :=
  (rfl)

/-- $`E_i^m` acts on a morphism by restricting the same underlying map. -/
@[simp]
theorem gradedDividedPowerRestrictionInclusion_map {N : GradedModuleCat.{v}
      (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
        (β + Finsupp.single i m))}
    (f : M ⟶ N) (x : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    gradedDividedPowerRestrictionInclusion P Λ β i m N
        (((gradedDividedPowerRestriction P Λ β i m).map f).hom x) =
      f.hom (gradedDividedPowerRestrictionInclusion P Λ β i m M x) :=
  (rfl)

/-! ### Exactness of $`E_i^m` -/

/-- The ungraded divided-power functor, from $`R^{\Lambda}(\beta + m\alpha_i)`-modules to
$`R^{\Lambda}(\beta)`-modules: the piece $`e(\beta, i^m)M` with the action of $`R^{\Lambda}(\beta)`
on the first strands. Forgetting gradings, {name}`gradedDividedPowerRestriction` is this functor;
see {forward}`gradedDividedPowerRestrictionCompToModuleCatIso`. -/
def dividedPowerRestriction :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).Corner ⥤
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner :=
  ModuleCat.restrictScalars
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))).toRingHom ⋙
    (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).cornerFunctor ⋙
      ModuleCat.restrictScalars (dividedPowerInitialBlockMap P Λ β i m).toRingHom

section Ungraded

variable (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
  (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)

/-- The additive inclusion of the ungraded divided-power piece $`e(\beta, i^m)N` into {lean}`N`. -/
def dividedPowerRestrictionInclusion : (dividedPowerRestriction P Λ β i m).obj N →+ N where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the ungraded divided-power piece is injective. -/
theorem dividedPowerRestrictionInclusion_injective :
    Function.Injective (dividedPowerRestrictionInclusion P Λ β i m N) :=
  Subtype.val_injective

/-- Elements of the ungraded divided-power piece are determined by their inclusion. -/
@[ext]
theorem dividedPowerRestriction_ext {x y : (dividedPowerRestriction P Λ β i m).obj N}
    (h : dividedPowerRestrictionInclusion P Λ β i m N x =
      dividedPowerRestrictionInclusion P Λ β i m N y) : x = y :=
  dividedPowerRestrictionInclusion_injective P Λ β i m N h

/-- The inclusion of a vector of the ungraded divided-power piece is fixed by $`e(\beta, i^m)`. -/
@[simp]
theorem dividedPowerConcatIdempotent_smul_dividedPowerRestrictionInclusion
    (y : (dividedPowerRestriction P Λ β i m).obj N) :
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
      (dividedPowerConcatIdempotent P Λ β i m) •
        dividedPowerRestrictionInclusion P Λ β i m N y =
      dividedPowerRestrictionInclusion P Λ β i m N y :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).smul_eq_self_of_mem_smul_top
    y.property

/-- Construct an element of the ungraded divided-power piece from a vector of {lean}`N` fixed by
$`e(\beta, i^m)`. -/
def dividedPowerRestrictionMk (x : N)
    (hx : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
      (dividedPowerConcatIdempotent P Λ β i m) • x = x) :
    (dividedPowerRestriction P Λ β i m).obj N :=
  ⟨x, (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).mem_smul_top_iff_smul_eq_self.2
    hx⟩

/-- Including a constructed element of the ungraded divided-power piece recovers the original
vector. -/
@[simp]
theorem dividedPowerRestrictionInclusion_dividedPowerRestrictionMk (x : N) (hx) :
    dividedPowerRestrictionInclusion P Λ β i m N (dividedPowerRestrictionMk P Λ β i m N x hx) =
      x :=
  (rfl)

/-- The vectors of {lean}`N` fixed by $`e(\beta, i^m)` are exactly those in the ungraded
divided-power piece. -/
@[simp]
theorem exists_dividedPowerRestrictionInclusion_eq_iff (x : N) :
    (∃ y, dividedPowerRestrictionInclusion P Λ β i m N y = x) ↔
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerConcatIdempotent P Λ β i m) • x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸
    dividedPowerConcatIdempotent_smul_dividedPowerRestrictionInclusion P Λ β i m N y,
    fun hx ↦ ⟨dividedPowerRestrictionMk P Λ β i m N x hx,
      dividedPowerRestrictionInclusion_dividedPowerRestrictionMk P Λ β i m N x hx⟩⟩

/-- $`R^{\Lambda}(\beta)` acts on the ungraded divided-power piece through the divided-power block
map and the total-content compression. -/
@[simp]
theorem dividedPowerRestrictionInclusion_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (dividedPowerRestriction P Λ β i m).obj N) :
    dividedPowerRestrictionInclusion P Λ β i m N (a • x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerInitialBlockMap P Λ β i m a).val •
          dividedPowerRestrictionInclusion P Λ β i m N x :=
  (rfl)

/-- The ungraded divided-power functor acts on a homomorphism by restricting the same
underlying map. -/
@[simp]
theorem dividedPowerRestrictionInclusion_map
    {N' : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).Corner}
    (f : N ⟶ N') (x : (dividedPowerRestriction P Λ β i m).obj N) :
    dividedPowerRestrictionInclusion P Λ β i m N' ((dividedPowerRestriction P Λ β i m).map f x) =
      f (dividedPowerRestrictionInclusion P Λ β i m N x) :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).coe_cornerFunctor_map_hom_apply _ x

end Ungraded

instance : (dividedPowerRestriction.{v} P Λ β i m).Additive := by
  unfold dividedPowerRestriction
  infer_instance

/-- The ungraded divided-power functor is left exact. -/
instance : Limits.PreservesFiniteLimits (dividedPowerRestriction.{v} P Λ β i m) := by
  unfold dividedPowerRestriction
  infer_instance

/-- The ungraded divided-power functor is right exact. -/
instance : Limits.PreservesFiniteColimits (dividedPowerRestriction.{v} P Λ β i m) := by
  unfold dividedPowerRestriction
  infer_instance

/-- Forgetting the grading, $`E_i^mM` is the ungraded divided-power piece of {lean}`M`. -/
def gradedDividedPowerRestrictionObjLinearEquiv :
    (gradedDividedPowerRestriction P Λ β i m).obj M ≃ₗ[(isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      (dividedPowerRestriction P Λ β i m).obj (toModuleCat.obj M) where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨y.val, y.property⟩
  -- The shift, the scalar restrictions and both corners keep the same underlying vectors and
  -- act through the same algebra maps, so every law holds by definition.
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The comparison with the ungraded divided-power functor does not change underlying vectors. -/
@[simp]
theorem dividedPowerRestrictionInclusion_gradedDividedPowerRestrictionObjLinearEquiv_apply
    (x : (gradedDividedPowerRestriction P Λ β i m).obj M) :
    dividedPowerRestrictionInclusion P Λ β i m (toModuleCat.obj M)
        (gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m M x) =
      gradedDividedPowerRestrictionInclusion P Λ β i m M x :=
  (rfl)

/-- The inverse comparison with the ungraded divided-power functor does not change underlying
vectors. -/
@[simp]
theorem gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionObjLinearEquiv_symm
    (y : (dividedPowerRestriction P Λ β i m).obj (toModuleCat.obj M)) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M
        ((gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m M).symm y) =
      dividedPowerRestrictionInclusion P Λ β i m (toModuleCat.obj M) y :=
  (rfl)

/-- $`E_i^m` followed by forgetting the grading is the ungraded divided-power functor. -/
def gradedDividedPowerRestrictionCompToModuleCatIso :
    gradedDividedPowerRestriction P Λ β i m ⋙ toModuleCat.{v} ≅
      toModuleCat.{v} ⋙ dividedPowerRestriction P Λ β i m :=
  NatIso.ofComponents
    (fun M ↦ (gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m M).toModuleIso)
    fun {X _} f ↦ by
      ext x
      exact dividedPowerRestriction_ext P Λ β i m _
        ((gradedDividedPowerRestrictionInclusion_map P Λ β i m X f x).trans
          (dividedPowerRestrictionInclusion_map P Λ β i m _ (toModuleCat.map f)
            (gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m X x)).symm)

/-- The components of the comparison are {name}`gradedDividedPowerRestrictionObjLinearEquiv`. -/
@[simp]
theorem gradedDividedPowerRestrictionCompToModuleCatIso_hom_app :
    (gradedDividedPowerRestrictionCompToModuleCatIso P Λ β i m).hom.app M =
      (gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m M).toModuleIso.hom :=
  NatIso.ofComponents_hom_app _ _ M

/-- The inverse components of the comparison are the inverse linear equivalences. -/
@[simp]
theorem gradedDividedPowerRestrictionCompToModuleCatIso_inv_app :
    (gradedDividedPowerRestrictionCompToModuleCatIso P Λ β i m).inv.app M =
      (gradedDividedPowerRestrictionObjLinearEquiv P Λ β i m M).toModuleIso.inv :=
  NatIso.ofComponents_inv_app _ _ M

instance : (gradedDividedPowerRestriction.{v} P Λ β i m).Additive := by
  unfold gradedDividedPowerRestriction
  infer_instance

/-- $`E_i^m` preserves exact sequences over every commutative coefficient ring. -/
theorem gradedDividedPowerRestriction_map_exact {S : ShortComplex (GradedModuleCat.{v}
    (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
      (β + Finsupp.single i m)))} (hS : S.Exact) :
    (S.map (gradedDividedPowerRestriction P Λ β i m)).Exact :=
  map_exact_of_compToModuleCatIso (gradedDividedPowerRestrictionCompToModuleCatIso P Λ β i m) hS

/-- $`E_i^m` is left exact. -/
instance : Limits.PreservesFiniteLimits (gradedDividedPowerRestriction.{v} P Λ β i m) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedDividedPowerRestrictionCompToModuleCatIso P Λ β i m)).1

/-- $`E_i^m` is right exact. -/
instance : Limits.PreservesFiniteColimits (gradedDividedPowerRestriction.{v} P Λ β i m) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedDividedPowerRestrictionCompToModuleCatIso P Λ β i m)).2

/-! ### Splitting $`e(\beta, m\alpha_i)` into divided powers -/

/-- *A homogeneous splitting of $`e(\beta, m\alpha_i)` into copies of $`e(\beta, i^m)`.* There are
elements $`g_a`, $`t_a` of $`R(m\alpha_i)`, indexed by the Artin exponents $`a`, whose
concatenations $`g'_a = \iota(e(\beta) \otimes g_a)` and $`t'_a = \iota(e(\beta) \otimes t_a)` in
the cyclotomic quotient satisfy $`g'_a e(\beta, i^m) = g'_a`, $`t'_a e(\beta, m\alpha_i) = t'_a`,
$`t'_a g'_b = \delta_{ab} e(\beta, i^m)` and $`\sum_a g'_a t'_a = e(\beta, m\alpha_i)`. Each $`t'_a`
intertwines the two actions of $`R^{\Lambda}(\beta)` on the first strands, cut by $`e(m\alpha_i)`
and by $`e(i^m)` on the last ones. The element $`g'_a` is homogeneous of degree
$`d_i(2|a| - m(m-1))` and $`t'_a` of the opposite degree. All of this holds for all parameters. -/
theorem exists_concat_mul_eq_ite_and_sum_mul_eq_concatIdempotent :
    ∃ g t : ArtinExponent (Finsupp.single i m).degree →
        QuiverHeckeAlgebra P (Finsupp.single i m).degree,
      (∀ a, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g a) * dividedPowerConcatIdempotent P Λ β i m =
        concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g a)) ∧
      (∀ a, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a) *
          concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) =
        concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a)) ∧
      (∀ a b, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a) *
          concat P Λ β.degree (Finsupp.single i m).degree
            (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g b) =
        if a = b then dividedPowerConcatIdempotent P Λ β i m else 0) ∧
      ∑ a, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g a) *
          concat P Λ β.degree (Finsupp.single i m).degree
            (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a) =
        concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) ∧
      (∀ a x, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a) *
          (contentInitialBlockMap P Λ β.degree (Finsupp.single i m).degree β
            (Finsupp.single i m) x).val =
        (dividedPowerInitialBlockMap P Λ β i m x).val *
          concat P Λ β.degree (Finsupp.single i m).degree
            (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a)) ∧
      (∀ a, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g a) ∈
        gradedPiece P (β.degree + (Finsupp.single i m).degree) Λ ((A.symmetrizer i : ℤ) *
          (2 * ∑ r, (a r : ℤ) - 2 * (Finsupp.single i m).degree.choose 2))) ∧
      (∀ a, concat P Λ β.degree (Finsupp.single i m).degree
          (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a) ∈
        gradedPiece P (β.degree + (Finsupp.single i m).degree) Λ (-((A.symmetrizer i : ℤ) *
          (2 * ∑ r, (a r : ℤ) - 2 * (Finsupp.single i m).degree.choose 2)))) := by
  classical
  obtain ⟨G, T, hG, hT, hTG, hGT, hGdeg, hTdeg⟩ :=
    exists_mul_eq_ite_and_sum_mul_eq_e_and_mem_gradedPiece P (Finsupp.single i m).degree i
  have hκ (x x' : CyclotomicQuiverHeckeAlgebra P β.degree Λ)
      (y y' : QuiverHeckeAlgebra P (Finsupp.single i m).degree) :
      concat P Λ _ _ (x ⊗ₜ[k] y) * concat P Λ _ _ (x' ⊗ₜ[k] y') =
        concat P Λ _ _ ((x * x') ⊗ₜ[k] (y * y')) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  have hβ := (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).eq
  have hν : contentIdempotent (P := P) (n := (Finsupp.single i m).degree) (Finsupp.single i m) =
      e fun _ => i := contentIdempotent_single_of_eq i (Finsupp.degree_single i m).symm
  have he' : concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) =
      concat P Λ _ _ (mkAlgHom (contentIdempotent β) ⊗ₜ[k] e fun _ => i) := by
    rw [concatIdempotent_eq_concat, hν]
  refine ⟨G, T, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, ?_, fun a x ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [dividedPowerConcatIdempotent_eq_concat, hκ, hβ, hG]
  · rw [he', hκ, hβ, hT]
  · rw [hκ, hβ, hTG, dividedPowerConcatIdempotent_eq_concat]
    split_ifs <;> simp
  · simp only [hκ, hβ]
    rw [← map_sum, ← TensorProduct.tmul_sum, hGT, he']
  · rw [val_contentInitialBlockMap_apply, val_dividedPowerInitialBlockMap_apply,
      ← concat_tmul β.degree (Finsupp.single i m).degree x.val, hν, hκ, hκ,
      IsIdempotentElem.mul_corner_val, IsIdempotentElem.corner_val_mul, hT,
      mul_eq_self_of_mul_eq_ite hTG hGT hT a]
  · simpa only [zero_add] using concat_tmul_mem_gradedPiece
      (mkAlgHom_contentIdempotent_mem_gradedPiece (n := β.degree) P Λ β) (hGdeg a)
  · simpa only [zero_add] using concat_tmul_mem_gradedPiece
      (mkAlgHom_contentIdempotent_mem_gradedPiece (n := β.degree) P Λ β) (hTdeg a)

/-! ### Graded restriction along $`m\alpha_i` splits into $`[m]_i!` copies of $`E_i^m` -/

section Splitting

variable {β i m} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g t : ι → CyclotomicQuiverHeckeAlgebra P (β.degree + (Finsupp.single i m).degree) Λ}
  (hg : ∀ a, g a * dividedPowerConcatIdempotent P Λ β i m = g a)
  (ht : ∀ a, t a *
    concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) = t a)
  (htg : ∀ a b, t a * g b = if a = b then dividedPowerConcatIdempotent P Λ β i m else 0)
  (hgt : ∑ a, g a * t a =
    concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m))
  (hcomm : ∀ a x, t a * (contentInitialBlockMap P Λ β.degree (Finsupp.single i m).degree β
    (Finsupp.single i m) x).val = (dividedPowerInitialBlockMap P Λ β i m x).val * t a)

include hg ht htg hgt in
/-- The additive decomposition $`e(\beta, m\alpha_i)M \cong (e(\beta, i^m)M)^{\iota}`,
$`x \mapsto (t_a x)_a` with inverse $`(y_a)_a \mapsto \sum_a g_a y_a`: this is
{name}`TauCeti.smulTopPiLinearEquiv` transported along {name}`gradedRestrictionObjAddEquivSmulTop`.
-/
private def restrictionAddEquivPi :
    (gradedRestriction P Λ β (Finsupp.single i m)).obj M ≃+
      (ι → (gradedDividedPowerRestriction P Λ β i m).obj M) :=
  (gradedRestrictionObjAddEquivSmulTop P Λ β _ M).trans
    (smulTopPiLinearEquiv (S := k) hg htg hgt ht
      (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m)).toAddEquiv

private theorem gradedDividedPowerRestrictionInclusion_restrictionAddEquivPi_apply
    (x : (gradedRestriction P Λ β (Finsupp.single i m)).obj M) (a : ι) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M
        (restrictionAddEquivPi P Λ M hg ht htg hgt x a) =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom
        k (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)) (t a) •
        gradedRestrictionInclusion P Λ β _ M x := by
  -- `restrictionAddEquivPi` only typechecks after unfolding `gradedDividedPowerRestriction`
  -- to the idempotent image, so rewriting with `AddEquiv.trans_apply` produces an ill-typed
  -- motive; instead chain the two application lemmas, which hold up to that unfolding.
  exact (coe_smulTopPiLinearEquiv_apply (S := k) hg htg hgt ht
    (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m)
    (gradedRestrictionObjAddEquivSmulTop P Λ β _ M x) a).trans
      (congrArg _ (coe_gradedRestrictionObjAddEquivSmulTop_apply P Λ β _ M x))

private theorem gradedRestrictionInclusion_restrictionAddEquivPi_symm_apply
    (y : ι → (gradedDividedPowerRestriction P Λ β i m).obj M) :
    gradedRestrictionInclusion P Λ β _ M ((restrictionAddEquivPi P Λ M hg ht htg hgt).symm y) =
      ∑ a, (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom
        k (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)) (g a) •
          gradedDividedPowerRestrictionInclusion P Λ β i m M (y a) := by
  -- As above, chain the application lemmas of the two composed equivalences rather than
  -- rewriting `AddEquiv.symm_trans_apply`, whose motive is ill-typed before unfolding.
  exact (gradedRestrictionInclusion_gradedRestrictionObjAddEquivSmulTop_symm_apply
    P Λ β _ M _).trans (coe_smulTopPiLinearEquiv_symm_apply (S := k) hg htg hgt ht
      (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m) y)

include hcomm in
/-- {name}`restrictionAddEquivPi` is linear over $`R^{\Lambda}(\beta)`, because each $`t_a`
intertwines the two actions. -/
private def restrictionLinearEquivPi :
    (gradedRestriction P Λ β (Finsupp.single i m)).obj M ≃ₗ[
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      (ι → (gradedDividedPowerRestriction P Λ β i m).obj M) :=
  (restrictionAddEquivPi P Λ M hg ht htg hgt).toLinearEquiv fun z x ↦
    funext fun a ↦ gradedDividedPowerRestriction_ext P Λ β i m M <| by
      simp only [Pi.smul_apply, gradedDividedPowerRestrictionInclusion_smul,
        gradedDividedPowerRestrictionInclusion_restrictionAddEquivPi_apply,
        gradedRestrictionInclusion_smul, smul_smul, ← map_mul, hcomm]

end Splitting

/-- *Graded restriction along $`m\alpha_i` splits into $`[m]_i!` copies of $`E_i^m`.* For every
graded $`R^{\Lambda}(\beta + m\alpha_i)`-module $`M`, graded restriction $`e(\beta, m\alpha_i)M`
along $`m\alpha_i`, shifted by $`d_im(1 - \langle h_i, \Lambda - \beta\rangle) + d_im(m-1)` (the
total shift $`\sum_t d_i(1 - \langle h_i, \Lambda - \beta\rangle + 2t)` of the {lean}`m`-fold
composite of $`E_i`), is isomorphic as a graded $`R^{\Lambda}(\beta)`-module to the direct sum over
the Artin exponents $`a` of $`E_i^mM\langle d_i(2|a| - m(m-1)/2)\rangle`. The shifts are the
exponents of $`[m]_i!`. The isomorphism and its inverse are given by fixed elements $`t_a`, $`g_a`
of $`R(m\alpha_i)` acting on the last strands, the same for every $`M`, so they commute with all
module maps. This gives $`E_i^m \cong E_i^{m^{\oplus[m]_i!}}` once $`E_i^m` is identified with
graded restriction along $`m\alpha_i`
({name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Composite")}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_iso_directSumObj_gradedColorRestrictionPow`).
-/
theorem exists_iso_directSumObj_gradedDividedPowerRestriction :
    ∃ g t : ArtinExponent (Finsupp.single i m).degree →
        QuiverHeckeAlgebra P (Finsupp.single i m).degree,
      ∀ M : GradedModuleCat.{v} (contentGradedPiece P Λ
        (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)),
      ∃ Φ : ((gradedRestriction P Λ β (Finsupp.single i m)).obj M).shiftObj
            ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) ≅
          directSumObj (fun a : ArtinExponent (Finsupp.single i m).degree ↦
            ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
              ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2))),
        (∀ x a, gradedDividedPowerRestrictionInclusion P Λ β i m M (Φ.hom.hom x a) =
          (isIdempotentElem_mkAlgHom_contentIdempotent
            (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
              (β + Finsupp.single i m)).compressAlgHom k
            (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
            (concat P Λ β.degree (Finsupp.single i m).degree
              (mkAlgHom (contentIdempotent β) ⊗ₜ[k] t a)) •
            gradedRestrictionInclusion P Λ β (Finsupp.single i m) M x) ∧
        ∀ y, gradedRestrictionInclusion P Λ β (Finsupp.single i m) M (Φ.inv.hom y) =
          ∑ a, (isIdempotentElem_mkAlgHom_contentIdempotent
            (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
              (β + Finsupp.single i m)).compressAlgHom k
            (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
            (concat P Λ β.degree (Finsupp.single i m).degree
              (mkAlgHom (contentIdempotent β) ⊗ₜ[k] g a)) •
            gradedDividedPowerRestrictionInclusion P Λ β i m M (y a) := by
  obtain ⟨g, t, hg, ht, htg, hgt, hcomm, hgdeg, htdeg⟩ :=
    exists_concat_mul_eq_ite_and_sum_mul_eq_concatIdempotent P Λ β i m
  refine ⟨g, t, fun M ↦ ⟨isoMk ((restrictionLinearEquivPi P Λ M hg ht htg hgt hcomm).trans
    (DirectSum.linearEquivFunOnFintype _ _ (fun a : ArtinExponent (Finsupp.single i m).degree ↦
      ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
        ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2)))).symm) fun p x ↦ ?_,
    fun x a ↦ gradedDividedPowerRestrictionInclusion_restrictionAddEquivPi_apply P Λ M hg ht htg
      hgt x a,
    fun y ↦ gradedRestrictionInclusion_restrictionAddEquivPi_symm_apply P Λ M hg ht htg hgt _⟩⟩
  -- Degree `p - s` in `e(β, mαᵢ)M` is detected by the components `tₐ x`, of degree
  -- `-σₐ + p - s` with `σₐ = dᵢ(2|a| - m(m-1))`; these are the degrees of the summands.
  have hcomp (a) := compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ
    (β + Finsupp.single i m) (hgdeg a)
  rw [mem_shiftObj_piece_iff, mem_gradedRestriction_obj_piece_iff,
    GradedAlgebra.mem_iff_forall_smul_mem_of_sum_mul_eq _ M.grading.piece hcomp
      (fun a ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ (htdeg a))
      (by rw [← hgt, map_sum]; exact Finset.sum_congr rfl fun a _ ↦ (map_mul _ _ _).symm)
      (concatIdempotent_smul_gradedRestrictionInclusion P Λ β _ M x),
    InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
  refine forall_congr' fun a ↦ ?_
  rw [mem_shiftObj_piece_iff, mem_gradedDividedPowerRestriction_obj_piece_iff]
  have hC : (((Finsupp.single i m).degree.choose 2 : ℕ) : ℤ) = m.choose 2 := by
    rw [Finsupp.degree_single]
  convert Iff.rfl using 3
  · rw [hC]
    ring
  · exact gradedDividedPowerRestrictionInclusion_restrictionAddEquivPi_apply P Λ M hg ht htg hgt x a

section IdempotentComparison

/-- For the divided-power idempotent $`e(i^m)`, $`\iota(e(\beta) \otimes e(i^m))` is the
divided-power block projection $`e(\beta, i^m)` of divided-power induction. -/
theorem blockConcat_dividedPowerIdempotent (i : I) (m : ℕ) :
    blockConcat P Λ β (Finsupp.single i m)
        (dividedPowerIdempotent P (Finsupp.single i m).degree i) =
      contentDividedPowerConcatIdempotent P Λ β i m := by
  rw [blockConcat_apply, ← compressAlgHom_dividedPowerConcatIdempotent,
    dividedPowerConcatIdempotent_eq_concat]

/-- For $`E = e(i^m)` the action is that of cyclotomic divided-power induction. -/
theorem val_idempotentInductionMap_dividedPowerIdempotent (i : I) (m : ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β (Finsupp.single i m)
        (isIdempotentElem_dividedPowerIdempotent P (Finsupp.single i m).degree i) x).val =
      (contentDividedPowerInductionMap P Λ β i m x).val := by
  rw [val_idempotentInductionMap_apply, val_contentDividedPowerInductionMap_apply,
    val_dividedPowerInitialBlockMap_apply]

end IdempotentComparison

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
