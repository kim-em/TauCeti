/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford algebras under base change of coefficients

Let $`q` be a quadratic form on $`R^n` and $`A` a commutative $`R`-algebra, and let $`q_A`, that is
{name}`QuadraticForm.baseChangeForm` applied to $`q` and $`A`, be the form on $`A^n` with the same
coefficients; nothing assumes $`2` invertible. The inclusion $`R^n \to A^n` sends $`q` to $`q_A`
({name}`QuadraticForm.baseChangeForm_algebraMap_comp`), so it induces a morphism of $`R`-algebras
{forward}`CliffordAlgebra.baseChangeHom` (for $`q` and $`A`), a map $`C(q) \to C(q_A)` with
$`\iota(x) \mapsto \iota(x_A)`. This is the characteristic-free analogue of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange")}`CliffordAlgebra.ofBaseChangeAux`,
which is stated for Mathlib's
{name (scope := "Mathlib.LinearAlgebra.QuadraticForm.TensorProduct")}`QuadraticForm.baseChange` and
so needs $`2` invertible. It preserves the even part and commutes with
{name (full := CliffordAlgebra.reverse)}`reverse`, and $`\iota(A^n)` is the $`A`-span of the images
of the coordinate vectors.

## Main results

* {forward}`CliffordAlgebra.baseChangeHom`: the algebra morphism $`C(q) \to C(q_A)`, with
  {forward}`CliffordAlgebra.baseChangeHom_ι`.
* {forward}`CliffordAlgebra.ι_eq_sum_smul_baseChangeHom`: every vector of $`\iota(A^n)` is an
  $`A`-linear combination of images of the coordinate vectors.
* {forward}`CliffordAlgebra.baseChangeHom_mem_even`,
  {forward}`CliffordAlgebra.baseChangeHom_reverse`: it preserves the even part and commutes with
  {name (full := CliffordAlgebra.reverse)}`reverse`.
* {forward}`CliffordAlgebra.baseChangeHom_self`,
  {forward}`CliffordAlgebra.baseChangeHom_baseChangeHom`: functoriality in $`A`. Over $`A = R` it is
  the identity, and for a tower $`R \to A \to B` the composite $`C(q) \to C(q_A) \to C((q_A)_B)` is
  $`C(q) \to C(q_B)`, both up to the identification of equal forms
  ({name}`QuadraticMap.IsometryEquiv.ofEq`), since $`q_R = q` and $`(q_A)_B = q_B` are equalities of
  forms, not of types.
-/

public section

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm baseChangeForm_algebraMap_comp)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] (q : QuadraticForm R (n → R))
  (A : Type*) [CommRing A] [Algebra R A]

/-- The morphism of {lean}`R`-algebras $`C(q) \to C(q_A)` induced by the inclusion $`R^n \to A^n`.
This is the analogue of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange")}`CliffordAlgebra.ofBaseChangeAux`
for {name}`QuadraticForm.baseChangeForm`, which needs no hypothesis on $`2`. -/
noncomputable def baseChangeHom : CliffordAlgebra q →ₐ[R] CliffordAlgebra (baseChangeForm q A) :=
  lift q ⟨(CliffordAlgebra.ι (baseChangeForm q A)).restrictScalars R ∘ₗ
      (Algebra.linearMap R A).compLeft n,
    fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        funext (LinearMap.compLeft_apply _ n x), Algebra.coe_linearMap, ι_sq_scalar,
        baseChangeForm_algebraMap_comp, ← IsScalarTower.algebraMap_apply]⟩

variable {q A}

/-- {name}`baseChangeHom` sends $`\iota(x)` to $`\iota(x_A)`. -/
@[simp]
theorem baseChangeHom_ι (x : n → R) :
    baseChangeHom q A (CliffordAlgebra.ι q x) =
      CliffordAlgebra.ι (baseChangeForm q A) (algebraMap R A ∘ x) := by
  rw [baseChangeHom, lift_ι_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    funext (LinearMap.compLeft_apply _ n x), Algebra.coe_linearMap]

/-- Every vector of $`\iota(A^n)` is an {lean}`A`-linear combination of images of vectors of
$`\iota(R^n)`: of the coordinate vectors. -/
theorem ι_eq_sum_smul_baseChangeHom (m : n → A) :
    CliffordAlgebra.ι (baseChangeForm q A) m =
      ∑ i, m i • baseChangeHom q A (CliffordAlgebra.ι q (Pi.single i 1)) := by
  conv_lhs => rw [pi_eq_sum_univ m]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, baseChangeHom_ι]
  congr 2
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, Ne.symm hj]

/-- {name}`baseChangeHom` preserves the even part. -/
theorem baseChangeHom_mem_even {x : CliffordAlgebra q} (hx : x ∈ even q) :
    baseChangeHom q A x ∈ even (baseChangeForm q A) := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hx ⊢
  induction x, hx using even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R A]
    exact SetLike.algebraMap_mem_graded _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, baseChangeHom_ι, baseChangeHom_ι]
    simpa only [add_zero] using SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero _ _ _) hx

/-- {name}`baseChangeHom` commutes with {name}`reverse`. -/
theorem baseChangeHom_reverse (x : CliffordAlgebra q) :
    baseChangeHom q A (reverse x) = reverse (baseChangeHom q A x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply R A, reverse.commutes]
  | ι x => rw [reverse_ι, baseChangeHom_ι, reverse_ι]
  | mul x y hx hy => rw [reverse.map_mul, map_mul, map_mul, hx, hy, reverse.map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- *Base change over {lean}`R` itself is the identity*, up to the identification of the equal
forms {lean}`q` and $`q_R`. -/
theorem baseChangeHom_self (x : CliffordAlgebra q) :
    baseChangeHom q R x =
      equivOfIsometry (QuadraticMap.IsometryEquiv.ofEq (QuadraticForm.baseChangeForm_self q).symm)
        x := by
  rw [equivOfIsometry_apply]
  refine AlgHom.congr_fun (CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, baseChangeHom_ι, map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.ofEq_apply,
    Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp]

/-- *Base change is transitive*: for a tower $`R \to A \to B`, $`C(q) \to C(q_A) \to C((q_A)_B)` is
$`C(q) \to C(q_B)` followed by the identification of the equal forms $`q_B` and $`(q_A)_B`. -/
theorem baseChangeHom_baseChangeHom (B : Type*) [CommRing B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] (x : CliffordAlgebra q) :
    baseChangeHom (baseChangeForm q A) B (baseChangeHom q A x) =
      equivOfIsometry (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm) (baseChangeHom q B x) := by
  rw [equivOfIsometry_apply]
  refine AlgHom.congr_fun (φ₁ := ((baseChangeHom (baseChangeForm q A) B).restrictScalars R).comp
      (baseChangeHom q A))
    (φ₂ := ((map (QuadraticMap.IsometryEquiv.ofEq
      (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm).toIsometry).restrictScalars R).comp
        (baseChangeHom q B))
    (CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, baseChangeHom_ι, map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.ofEq_apply,
    IsScalarTower.algebraMap_eq R A B, RingHom.coe_comp, Function.comp_assoc]

end CliffordAlgebra
