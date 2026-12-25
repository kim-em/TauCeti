/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Polynomial.Laurent.Specialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Specializing q-sesquilinear forms at a unit

Let $`R` be a commutative ring. For a unit $`\varepsilon` of $`R` and a module $`N` over
$`R[q,q^{-1}]`, the specialization $`N_\varepsilon` =
{forward_lean (ns := TauCeti)}`TauCeti.LaurentSpecialization ε N` is the base change of $`N` along
evaluation at $`q = \varepsilon`; on it $`q` acts as $`\varepsilon`.

A sesquilinear form $`b : N_1 \times N_2 \to R[q,q^{-1}]`, antilinear in its first argument for the
involution $`q \mapsto q^{-1}` ({name}`LaurentPolynomial.invert`) and linear in its second,
specializes to an $`R`-bilinear form on $`{N_1}_{\varepsilon_1} \times {N_2}_{\varepsilon_2}` with
values $`\operatorname{laurentEval}(\varepsilon_2, b(x, y))` whenever
$`\varepsilon_1^{-1} = \varepsilon_2`: evaluating $`\operatorname{invert}(p)` at $`\varepsilon_2` is
evaluating $`p` at $`\varepsilon_2^{-1}`. Taking $`\varepsilon_1 = \varepsilon_2 = \varepsilon`
needs $`\varepsilon^{-1} = \varepsilon`; over $`R = \mathbb{Z}` this is automatic, the two units
being $`q = 1` and $`q = -1`. This is how the q-Euler form of a graded category specializes.

Specialization does not preserve nondegeneracy: over a nontrivial coefficient ring, the Laurent
matrix with rows $`(1, q)` and $`(q, 1)` has determinant $`1 - q^2`, which is a non-zero-divisor,
while its value at any $`\varepsilon` with $`\varepsilon^{-1} = \varepsilon` has determinant zero.

## Main definitions

* {forward}`LinearMap.laurentSpecialize`: the specialization of a q-sesquilinear form.

## Main results

* {forward}`LinearMap.laurentSpecialize_mk_mk`: the specialized form is evaluation of the original
  one.
* {forward}`TauCeti.exists_nondegenerate_and_not_nondegenerate_map_laurentEval`: nondegeneracy of a
  Laurent-polynomial matrix need not survive evaluation at $`q = \pm1`.

## References

* Zsuzsanna Dancso and Anthony Licata, "Koszul algebras and flow lattices", *Journal of
  Combinatorial Theory, Series A* *185* (2022), Sections 1.2 and 3.1, on the specialization of
  the q-Euler form and the warning that it may become degenerate.
-/

public section

open LaurentPolynomial

namespace LinearMap

open TauCeti TauCeti.LaurentSpecialization

variable {R : Type*} [CommRing R] {ε₁ ε₂ : Rˣ}
variable {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R[T;T⁻¹] N₁] [Module R N₁]
  [IsScalarTower R R[T;T⁻¹] N₁] [AddCommGroup N₂] [Module R[T;T⁻¹] N₂] [Module R N₂]
  [IsScalarTower R R[T;T⁻¹] N₂]

/-- A q-sesquilinear form evaluated at $`q = \varepsilon_2`, as an {lean}`R`-bilinear form on the
unspecialized modules. -/
private noncomputable def laurentEvalForm
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹]) :
    N₁ →ₗ[R] N₂ →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => laurentEval ε₂ (b x y))
    (fun x₁ x₂ y => by rw [LinearMap.map_add₂, map_add])
    (fun r x y => by
      rw [← algebraMap_smul (A := R[T;T⁻¹]) r x, LinearMap.map_smulₛₗ₂, smul_eq_mul, map_mul]
      simp)
    (fun x y₁ y₂ => by rw [map_add, map_add])
    (fun r x y => by
      rw [← algebraMap_smul (A := R[T;T⁻¹]) r y, map_smul, smul_eq_mul, map_mul]
      simp)

/-- The evaluated form takes the values of {lean}`b` evaluated at {lean}`ε₂`. -/
private theorem laurentEvalForm_apply
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (x : N₁) (y : N₂) :
    laurentEvalForm (ε₂ := ε₂) b x y = laurentEval ε₂ (b x y) :=
  LinearMap.mk₂_apply ..

/-- *The specialization of a q-sesquilinear form*, at $`q = \varepsilon_1` in the first argument and
at $`q = \varepsilon_2` in the second, for units with $`\varepsilon_1^{-1} = \varepsilon_2`. The
form {lean}`b` is antilinear in its first argument for $`q \mapsto q^{-1}` and linear in its second;
its specialization is the {lean}`R`-bilinear form on the specialized modules whose values are the
values of {lean}`b` evaluated at {lean}`ε₂`. Taking $`\varepsilon_1 = \varepsilon_2 = \varepsilon`
specializes both arguments at a unit with $`\varepsilon^{-1} = \varepsilon`; over $`\mathbb{Z}` this
holds for both units, $`q = 1` and $`q = -1`. -/
noncomputable def laurentSpecialize
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    LaurentSpecialization ε₁ N₁ →ₗ[R] LaurentSpecialization ε₂ N₂ →ₗ[R] R :=
  (LaurentSpecialization.lift ε₂
    (LaurentSpecialization.lift ε₁ (laurentEvalForm (ε₂ := ε₂) b) (fun x => by
      ext y
      rw [laurentEvalForm_apply, LinearMap.map_smulₛₗ₂]
      simpa [laurentEvalForm_apply, ← hε, smul_eq_mul] using
        mul_comm (laurentEval ε₂ (b x y)) (ε₁ : R))).flip
    (fun y => by
      apply LaurentSpecialization.hom_ext ε₁
      intro x
      simp only [LinearMap.flip_apply, LinearMap.smul_apply, lift_mk, laurentEvalForm_apply]
      rw [map_smul, smul_eq_mul, map_mul, laurentEval_T_one]
      rfl)).flip

/-- *The specialized form is the evaluated form*: on specialized elements its value is the value
of the Laurent form evaluated at {lean}`ε₂`. -/
@[simp]
theorem laurentSpecialize_mk_mk
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) (x : N₁) (y : N₂) :
    b.laurentSpecialize hε (LaurentSpecialization.mk ε₁ x) (LaurentSpecialization.mk ε₂ y) =
      laurentEval ε₂ (b x y) := by
  simp [laurentSpecialize, LinearMap.flip_apply, laurentEvalForm_apply]

end LinearMap

namespace TauCeti

open scoped Polynomial

/-- *Specialization need not preserve nondegeneracy.* Over a nontrivial commutative ring {lean}`R`,
some two-by-two Laurent-polynomial matrix is nondegenerate while its value at every unit
$`\varepsilon` with $`\varepsilon^{-1} = \varepsilon` is degenerate; over $`\mathbb{Z}` these are
both specializations $`q = 1` and $`q = -1`. The witness has rows $`(1, q)` and $`(q, 1)`, with
determinant $`1 - q^2`, a non-zero-divisor. -/
theorem exists_nondegenerate_and_not_nondegenerate_map_laurentEval (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹], M.Nondegenerate ∧
      ∀ ε : Rˣ, ε⁻¹ = ε → ¬ (M.map (laurentEval ε)).Nondegenerate := by
  refine ⟨!![1, T 1; T 1, 1], .of_det_mem_nonZeroDivisors ?_, fun ε hε hM => ?_⟩
  · have hmonic : (Polynomial.X ^ 2 - Polynomial.C 1 : R[X]).Monic :=
      Polynomial.monic_X_pow_sub_C 1 two_ne_zero
    have hmem := IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (Polynomial.X : R[X]))
      R[T;T⁻¹] (Submonoid.mem_map_of_mem _ hmonic.mem_nonZeroDivisors)
    rw [algebraMap_eq_toLaurent] at hmem
    have hdet : Matrix.det !![(1 : R[T;T⁻¹]), T 1; T 1, 1] =
        Polynomial.toLaurent (Polynomial.X ^ 2 - Polynomial.C 1 : R[X]) * -1 := by
      simp [Matrix.det_fin_two_of, sq, ← T_add]
    rw [hdet]
    exact mul_mem hmem isUnit_one.neg.mem_nonZeroDivisors
  · have hεε : (ε : R) * ε = 1 := by
      simpa [hε] using Units.inv_mul ε
    have h := hM.separatingRight.eq_zero_of_mulVec_eq_zero (v := ![(ε : R), -1]) (by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hεε])
    simpa using congrFun h 1

end TauCeti
