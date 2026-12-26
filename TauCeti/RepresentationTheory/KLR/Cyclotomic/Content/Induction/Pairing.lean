/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.ExtEuler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius reciprocity for the cyclotomic functors on graded classes

Over a field and for homogeneous parameters, graded cyclotomic induction
$`M \mapsto R^{\Lambda}(\beta + \nu)e(\beta,\nu) \otimes_{R^{\Lambda}(\beta)} M` sends finitely
generated graded projectives to finitely generated graded projectives, so it acts on graded
Grothendieck groups of projectives
({forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionK0`). For $`\nu = \alpha_i` this
is the action of the functor $`F_i`. No exactness of induction is needed for this.

Pair a class $`x` of finite graded projective $`R^{\Lambda}(\beta)`-modules with a
finite-dimensional graded module $`N` by
$`\langle x, N\rangle = \sum_d \dim_k \operatorname{Hom}(P, N)_d q^d` for $`[P] = x`
({name}`TauCeti.gradedProjectiveExtEulerTarget`), q-antilinear in $`x`. Graded Frobenius reciprocity
$`\operatorname{Hom}(\operatorname{Ind} P, N) \cong \operatorname{Hom}(P, e(\beta,\nu)N)` gives
$`\langle\operatorname{Ind} x, N\rangle = \langle x, e(\beta,\nu)N\rangle`. With the shift
$`\langle d_i(1 - \langle h_i, \Lambda - \beta\rangle)\rangle` in the definition of $`E_i`, this
becomes the adjunction formula of Kang–Kashiwara §6,

$`\langle F_i x, N\rangle = q_i^{\langle h_i, \Lambda - \beta\rangle - 1} \langle x, E_i N\rangle`,
where $`q_i = q^{d_i}`.

When $`N` is itself the class of a graded projective (the cyclotomic quotient is
finite-dimensional), this is the pairing
$`\langle [P], [P'] \rangle = \operatorname{gdim} \operatorname{Hom}(P, P')` on graded projective
classes.

## Main definitions

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionK0`: graded cyclotomic induction
  on graded Grothendieck groups of finite graded projectives.

## Main results

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedHomShiftCoordinate_gradedInductionK0` and
  {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEulerTarget_gradedInductionK0`:
  $`\langle\operatorname{Ind} x, N\rangle = \langle x, e(\beta,\nu)N\rangle`.
* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEulerTarget_gradedInductionK0_single`
  (the adjunction formula):
  $`\langle F_i x, N\rangle = q_i^{\langle h_i, \Lambda - \beta\rangle - 1} \langle x, E_i N\rangle`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. 190 (2012), §6.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂

section K0

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous] (Λ : I → ℕ)
  (β ν : I →₀ ℕ)

/-- *Graded cyclotomic induction on graded projective classes*,
$`[M] \mapsto [R^{\Lambda}(\beta + \nu)e(\beta,\nu) \otimes M]`, from
$`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}(\beta))` to
$`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}(\beta + \nu))`. For
{forward_lean}`ν = Finsupp.single i 1` it is the action of $`F_i`. -/
abbrev gradedInductionK0 :
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree) β)) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) :=
  IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)
    (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)

end K0

section Pairing

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} [Fact P.IsHomogeneous] {Λ : I → ℕ}
  {β ν : I →₀ ℕ}

/-- *Frobenius reciprocity on graded Hom dimensions* for cyclotomic induction:
$`\sum_j \dim_k \operatorname{Hom}(\operatorname{Ind} P, N\{j\}) q^j = \sum_j \dim_k \operatorname{Hom}(P, (e(\beta,\nu)N)\{j\}) q^j`.
-/
theorem gradedHomShiftCoordinate_gradedInductionK0
    (N : GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedHomShiftCoordinate N (gradedInductionK0 P Λ β ν x) =
      gradedHomShiftCoordinate ((gradedRestriction P Λ β ν).obj N) x := by
  rw [IsIdempotentElem.gradedHomShiftCoordinate_gradedFiniteProjectiveModulesK0Induction]
  exact LinearMap.congr_fun (Iso.gradedHomShiftCoordinate_congr
    (M := (GradedModuleCat.restrictScalars _ _).obj
      ((IsIdempotentElem.gradedCornerFunctor _ _).obj N))
    ((gradedCornerFunctorCompRestrictScalarsIso P Λ β ν).app N)) x

/-- *Cyclotomic induction is adjoint to restriction on graded classes*:
$`\langle \operatorname{Ind} x, N \rangle = \langle x, e(\beta,\nu)N \rangle` for the pairing
$`\langle [P], N \rangle = \operatorname{gdim} \operatorname{Hom}(P, N)` of graded projective
classes with finite-dimensional graded modules. -/
theorem gradedProjectiveExtEulerTarget_gradedInductionK0
    (N : GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedProjectiveExtEulerTarget N (gradedInductionK0 P Λ β ν x) =
      gradedProjectiveExtEulerTarget ((gradedRestriction P Λ β ν).obj N) x := by
  rw [gradedProjectiveExtEulerTarget_apply, gradedProjectiveExtEulerTarget_apply,
    gradedHomShiftCoordinate_gradedInductionK0]

variable (i : I)

/-- Frobenius reciprocity for $`F_i` and the normalized $`E_i` on graded Hom dimensions. The right
adjoint of $`F_i` is the unshifted restriction $`e(\beta,i)`; the normalized $`E_i` is its shift by
$`\langle d_i(1 - \langle h_i, \Lambda - \beta\rangle)\rangle`, which appears as the factor
$`q^{d_i(1 - \langle h_i, \Lambda - \beta\rangle)}`. -/
theorem gradedHomShiftCoordinate_gradedInductionK0_single
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedHomShiftCoordinate N (gradedInductionK0 P Λ β (Finsupp.single i 1) x) =
      T (A.symmetrizer i * (1 - A.corootPairing Λ β i)) *
        gradedHomShiftCoordinate ((gradedColorRestriction P Λ β i).obj N) x := by
  -- `Eᵢ N` is the shift of `e(β,i)N`, with the finiteness instance of the shifted module.
  have h : gradedHomShiftCoordinate ((gradedColorRestriction P Λ β i).obj N) x =
      T (-(A.symmetrizer i * (1 - A.corootPairing Λ β i))) *
        gradedHomShiftCoordinate ((gradedRestriction P Λ β (Finsupp.single i 1)).obj N) x :=
    gradedHomShiftCoordinate_shiftObj _ _ x
  rw [gradedHomShiftCoordinate_gradedInductionK0, h, ← mul_assoc, ← T_add, add_neg_cancel,
    T_zero, one_mul]

/-- *The adjunction formula for $`F_i` and $`E_i`* (Kang–Kashiwara §6): for a class {lean}`x` of
graded projective $`R^{\Lambda}(\beta)`-modules and a finite-dimensional graded
$`R^{\Lambda}(\beta + \alpha_i)`-module {lean}`N`,
$`\langle F_i x, N\rangle = q_i^{\langle h_i, \Lambda - \beta\rangle - 1} \langle x, E_i N\rangle`
with $`q_i = q^{d_i}`, for the pairing
$`\langle [P], N \rangle = \operatorname{gdim} \operatorname{Hom}(P, N)`. -/
theorem gradedProjectiveExtEulerTarget_gradedInductionK0_single
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedProjectiveExtEulerTarget N (gradedInductionK0 P Λ β (Finsupp.single i 1) x) =
      T (A.symmetrizer i * (A.corootPairing Λ β i - 1)) *
        gradedProjectiveExtEulerTarget ((gradedColorRestriction P Λ β i).obj N) x := by
  rw [gradedProjectiveExtEulerTarget_apply, gradedProjectiveExtEulerTarget_apply,
    gradedHomShiftCoordinate_gradedInductionK0_single, map_mul, invert_T]
  congr 2
  ring

end Pairing

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
