/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.PrimitiveRepsCard
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.RingTheory.Polynomial.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# The polynomial of an $`\operatorname{SL}(2, \mathbb{Z})`-invariant function over the cyclic
$`n`-isogenies

Let $`n` be a positive integer. An integral matrix is _primitive_ when the greatest common divisor
of its entries is one ({name}`TauCeti.IsPrimitive`). Left multiplication by
$`\operatorname{SL}(2, \mathbb{Z})` permutes the primitive integral matrices of determinant $`n`,
and the upper-triangular matrices $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` with $`ad = n`,
$`0 \le b < d` and $`\gcd(a, b, d) = 1` represent the orbits
({forward_lean}`FixedDetMatrices.primitiveReps n`). These orbits correspond to the sublattices
$`L' \subseteq L` of index $`n` with cyclic quotient $`L / L'`, that is, to the cyclic
$`n`-isogenies out of the complex elliptic curve $`\mathbb{C} / L`.

For a function $`f` on the upper half-plane, the value of
{forward}`TauCeti.ModularForm.cyclicIsogenyPolynomial` at $`n`, $`f` and $`\tau` is the monic
polynomial

  $`\prod_{\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)} \left(X - f\left(\frac{a \tau + b}{d}\right)\right)`

over these representatives. For $`f = j` it is the classical modular polynomial
$`\Phi_n(j(\tau), X)`. When $`f` is $`\operatorname{SL}(2, \mathbb{Z})`-invariant, so is this
polynomial: right multiplication by $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` permutes the
orbits, and $`f(A \tau)` depends only on the orbit of $`A`. The value $`f(A \tau)` at _every_
primitive matrix $`A` of determinant $`n`, not only at a representative, is a root; in particular
$`f(n \tau)` is. When $`f` is holomorphic, so are the coefficients. The coefficients of
$`\Phi_n(j(\tau), X)` are therefore holomorphic $`\operatorname{SL}(2, \mathbb{Z})`-invariant
functions: these are the inputs to the $`q`-expansion argument that makes $`\Phi_n` a polynomial in
$`j` with integer coefficients, and the root property at a fixed point $`A \tau = \tau` of a
primitive matrix is what makes the value of $`j` at an imaginary quadratic point an algebraic
integer.

The matrices act on the upper half-plane through {name}`FixedDetMatrices.toGLReal`. Right
multiplication on the representatives is the shared {name}`TauCeti.repsRightMul`, and the invariance
proof follows that of the level-one Hecke operators,
{name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.Hecke")}`TauCeti.heckeSlashLevelOne_slash_eq`
in {module -checked}`TauCeti.NumberTheory.ModularForms.LevelOne.Hecke`: the factor of $`A` at
$`\gamma \tau` is the factor at $`\tau` of the representative of $`A \gamma`, and
{name}`TauCeti.image_repsRightMul_primitiveReps` makes this a permutation.

## Main definitions

* {forward}`TauCeti.ModularForm.cyclicIsogenyPolynomial` (at $`n`, $`f` and $`\tau`): the
  polynomial $`\prod (X - f(A \tau))` over {forward_lean}`A ∈ FixedDetMatrices.primitiveReps n`.

## Main results

* {forward}`TauCeti.ModularForm.cyclicIsogenyPolynomial_smul`: for
  $`\operatorname{SL}(2, \mathbb{Z})`-invariant $`f`, the polynomial takes the same value at
  $`\gamma \tau` as at $`\tau`.
* {forward}`TauCeti.ModularForm.roots_cyclicIsogenyPolynomial`: its roots are the values
  $`f(A \tau)` over the representatives, and
  {forward}`TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial`: for invariant $`f`, $`f(A \tau)` is
  a root for every primitive $`A` of determinant $`n`; in particular
  ({forward}`TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial_scaleGL_smul`) $`f(n \tau)` is,
  where $`n \tau` = {name}`TauCeti.scaleGL` $`n \bullet \tau`.
* {forward}`TauCeti.ModularForm.mdifferentiable_coeff_cyclicIsogenyPolynomial`: for holomorphic $`f`
  the coefficients are holomorphic.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §11.C (the modular equation: the orbit
  representatives of the primitive matrices of determinant $`m` and the invariance of
  $`\Phi_m(j(\tau), X)`).
* S. Lang, _Elliptic Functions_, Chapter 5 (the modular equation).
-/

public section

open Matrix Polynomial UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti.ModularForm

open FixedDetMatrices

/-! ### The polynomial over the cyclic $`n`-isogenies -/

variable (n : ℕ) [NeZero n]

/-- *The polynomial of {lean}`f` over the cyclic {lean}`n`-isogenies*:
$`\prod \left(X - f\left(\frac{a \tau + b}{d}\right)\right)` over the primitive upper-triangular
representatives $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` of determinant {lean}`n`. For
$`f = j` this is the classical modular polynomial $`\Phi_n(j(\tau), X)`. -/
noncomputable def cyclicIsogenyPolynomial (f : ℍ → ℂ) (τ : ℍ) : ℂ[X] :=
  ∏ A ∈ primitiveReps (n : ℤ), (X - C (f (toGLReal (NeZero.ne (n : ℤ)) A • τ)))

/-- The defining equation of {name}`cyclicIsogenyPolynomial`: the product of the linear factors
$`X - f(A \tau)` over the primitive representatives $`A`. -/
theorem cyclicIsogenyPolynomial_def (f : ℍ → ℂ) (τ : ℍ) :
    cyclicIsogenyPolynomial n f τ =
      ∏ A ∈ primitiveReps (n : ℤ), (X - C (f (toGLReal (NeZero.ne (n : ℤ)) A • τ))) := (rfl)

variable {n}

/-- The polynomial over the cyclic {lean}`n`-isogenies is monic. -/
theorem monic_cyclicIsogenyPolynomial (f : ℍ → ℂ) (τ : ℍ) :
    (cyclicIsogenyPolynomial n f τ).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The degree of the polynomial over the cyclic {lean}`n`-isogenies is the number of cyclic
{lean}`n`-isogenies. -/
@[simp]
theorem natDegree_cyclicIsogenyPolynomial (f : ℍ → ℂ) (τ : ℍ) :
    (cyclicIsogenyPolynomial n f τ).natDegree = (primitiveReps (n : ℤ)).card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

/-- The cyclic-isogeny polynomial at level {lean}`n` has degree equal to Dedekind's ψ of {lean}`n`.
-/
theorem natDegree_cyclicIsogenyPolynomial_eq_dedekindPsi (f : ℍ → ℂ) (τ : ℍ) :
    ((cyclicIsogenyPolynomial n f τ).natDegree : ℤ) = ArithmeticFunction.dedekindPsi n := by
  rw [natDegree_cyclicIsogenyPolynomial, card_primitiveReps, Int.natAbs_natCast]

/-- The roots of the polynomial over the cyclic {lean}`n`-isogenies, with multiplicity, are the
values $`f(A \tau)` at the representatives $`A`. -/
theorem roots_cyclicIsogenyPolynomial (f : ℍ → ℂ) (τ : ℍ) :
    (cyclicIsogenyPolynomial n f τ).roots =
      (primitiveReps (n : ℤ)).val.map
        fun A ↦ f (toGLReal (NeZero.ne (n : ℤ)) A • τ) := by
  rw [cyclicIsogenyPolynomial_def, roots_prod_X_sub_C_map]

/-- *The polynomial over the cyclic {lean}`n`-isogenies of an
$`\operatorname{SL}(2, \mathbb{Z})`-invariant function is
$`\operatorname{SL}(2, \mathbb{Z})`-invariant*: it takes the same value at $`\gamma \tau` as at
{lean}`τ`. -/
theorem cyclicIsogenyPolynomial_smul {f : ℍ → ℂ} (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    cyclicIsogenyPolynomial n f (γ • τ) = cyclicIsogenyPolynomial n f τ := by
  classical
  have hn : (n : ℤ) ≠ 0 := NeZero.ne (n : ℤ)
  have hSL (g : SL(2, ℤ)) (z : ℍ) : SpecialLinearGroup.mapGL ℝ g • z = g • z :=
    (MulAction.compHom_smul_def _ _ _).symm
  -- the factor of `A` at `γ τ` is the factor at `τ` of the representative of `A γ`
  have hperm (A : FixedDetMatrix (Fin 2) ℤ n) :
      X - C (f (toGLReal hn A • γ • τ)) =
        X - C (f (toGLReal hn (repsRightMul hn γ⁻¹ A) • τ)) := by
    rw [toGLReal_repsRightMul, inv_inv, mul_smul, mul_smul, hSL, hSL, hf]
  rw [cyclicIsogenyPolynomial_def, cyclicIsogenyPolynomial_def,
    Finset.prod_congr rfl fun A _ ↦ hperm A,
    ← Finset.prod_image (f := fun A ↦ X - C (f (toGLReal hn A • τ)))
      (repsRightMul_injOn_primitiveReps hn γ⁻¹), image_repsRightMul_primitiveReps]

/-- For an $`\operatorname{SL}(2, \mathbb{Z})`-invariant {lean}`f`, the value $`f(A \tau)` at
*every* primitive integral matrix {lean}`A` of determinant {lean}`n` is a root of the polynomial
over the cyclic {lean}`n`-isogenies at {lean}`τ`. -/
theorem isRoot_cyclicIsogenyPolynomial {f : ℍ → ℂ}
    (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : IsPrimitive A.val) (τ : ℍ) :
    (cyclicIsogenyPolynomial n f τ).IsRoot
      (f (toGLReal (NeZero.ne (n : ℤ)) A • τ)) := by
  have hn : (n : ℤ) ≠ 0 := NeZero.ne (n : ℤ)
  obtain ⟨g, hg⟩ := exists_smul_mem_primitiveReps hn hA
  rw [IsRoot, cyclicIsogenyPolynomial_def, eval_prod]
  refine Finset.prod_eq_zero hg ?_
  rw [toGLReal_smul_smul, hf]
  simp

/-- For an $`\operatorname{SL}(2, \mathbb{Z})`-invariant {lean}`f`, the value $`f(n \tau)` is a root
of the polynomial over the cyclic {lean}`n`-isogenies at {lean}`τ`, where $`n \tau` =
{name}`TauCeti.scaleGL` $`n \bullet \tau` is the action of $`\operatorname{diag}(n, 1)`. For
$`f = j` this is the classical identity $`\Phi_n(j(\tau), j(n \tau)) = 0`. -/
theorem isRoot_cyclicIsogenyPolynomial_scaleGL_smul {f : ℍ → ℂ}
    (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) (τ : ℍ) :
    (cyclicIsogenyPolynomial n f τ).IsRoot (f (scaleGL n • τ)) := by
  rw [← toGLReal_diagonal_one n]
  exact isRoot_cyclicIsogenyPolynomial hf
    (isPrimitive_def.2 ⟨(entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simp⟩) τ

/-- *The coefficients of the polynomial over the cyclic {lean}`n`-isogenies of a holomorphic
function are holomorphic.* -/
theorem mdifferentiable_coeff_cyclicIsogenyPolynomial {f : ℍ → ℂ} (hf : MDiff f) (k : ℕ) :
    MDiff fun τ : ℍ ↦ (cyclicIsogenyPolynomial n f τ).coeff k :=
  TauCeti.UpperHalfPlane.mdifferentiable_coeff_prod_X_sub_C
    (a := fun A τ ↦ f (toGLReal _ A • τ)) _
    (fun A _ ↦ MDifferentiable.comp hf
      (mdifferentiable_toGLReal_smul (Int.natCast_pos.2 (NeZero.pos n)) A)) k

end TauCeti.ModularForm
