/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.RingTheory.Ideal.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficients of a group algebra on left cosets

For a subgroup $`U` of a group $`G`, pushing the coefficients of $`b \in A[G]` forward along
$`G \to G / U` gives the coset function $`g U \mapsto \sum_{h \in g U} b(h)` of $`b`. This file
records how left multiplication by a monomial acts on coset functions, and defines the left ideal
$`\mathfrak{J}_U` of the elements whose coset function vanishes. Such elements act by $`0` on the
$`U`-fixed vectors of every representation of $`G`
({name (scope := "TauCeti.RepresentationTheory.HeckeOperator.Basic")}`Representation.asAlgebraHom_apply_eq_zero_of_mem_cosetFunctionKer`),
so the action of the group algebra on $`U`-fixed vectors factors through coset functions. For a
given representation further elements may act by $`0`.

## Main definitions

* {forward}`Subgroup.cosetFunctionKer` applied to $`U` and $`A`: the left ideal $`\mathfrak{J}_U` of
  $`A[G]` of the elements with vanishing coset function on $`G / U`.

## Main results

* {forward}`MonoidAlgebra.mapDomain_coeff_single_mul_apply`: left multiplication by $`r[x]`
  multiplies the coset function by $`r` and translates it by $`x^{-1}`.
* {forward}`Subgroup.mem_cosetFunctionKer`, {forward}`Subgroup.single_sub_one_mem_cosetFunctionKer`:
  membership in $`\mathfrak{J}_U`, and the differences $`\operatorname{single}(u, 1) - 1`,
  $`u \in U`, lie in it. Over a ring they generate it
  ({name (scope := "TauCeti.Algebra.MonoidAlgebra.Exactness")}`Subgroup.cosetFunctionKer_eq_span`,
  in {module -checked}`TauCeti.Algebra.MonoidAlgebra.Exactness`).
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

/-- Left multiplication by $`r[x]` multiplies the coset function of $`b \in A[G]` by {lean}`r` and
translates it by $`x^{-1}`: the coset function of $`r[x] \cdot b` at $`g U` is {lean}`r` times that
of {lean}`b` at $`x^{-1} g U`. -/
theorem mapDomain_coeff_single_mul_apply {A G : Type*} [Semiring A] [Group G]
    {U : Subgroup G} (x : G) (r : A) (b : MonoidAlgebra A G) (g : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ U) (single x r * b).coeff (g : G ⧸ U) =
      r * Finsupp.mapDomain QuotientGroup.mk b.coeff ((x⁻¹ * g : G) : G ⧸ U) := by
  classical
  refine induction_linear b (by simp)
    (fun b₁ b₂ h₁ h₂ ↦ by simp [mul_add, Finsupp.mapDomain_add, h₁, h₂]) fun y s ↦ ?_
  simp only [single_mul_single, coeff_single, Finsupp.mapDomain_single, Finsupp.single_apply,
    mul_ite, mul_zero]
  have h_eq : (g : G ⧸ U) = ((x * y : G) : G ⧸ U) ↔
      ((x⁻¹ * g : G) : G ⧸ U) = (y : G ⧸ U) := by simp [QuotientGroup.eq, mul_assoc]
  simp [h_eq]

/-! ### The left ideal of elements with vanishing coset function -/

section CosetFunctionKer

variable {G : Type*} [Group G]

/-- *The left ideal $`\mathfrak{J}_U` of $`A[G]`* of the elements $`b` whose coset function
$`g U \mapsto \sum_{h \in g U} b(h)` on $`G / U` vanishes. It is a left ideal because left
multiplication by a monomial only translates and rescales the coset function
({name}`MonoidAlgebra.mapDomain_coeff_single_mul_apply`); over a ring it is the left ideal generated
by the differences $`\operatorname{single}(u, 1) - 1`, $`u \in U`
({name (scope := "TauCeti.Algebra.MonoidAlgebra.Exactness")}`Subgroup.cosetFunctionKer_eq_span`). -/
noncomputable def _root_.Subgroup.cosetFunctionKer (U : Subgroup G) (A : Type*) [Semiring A] :
    Ideal (MonoidAlgebra A G) where
  carrier := {b | Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ U) b.coeff = 0}
  add_mem' {b₁ b₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, coeff_add, Finsupp.mapDomain_add] at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hb ⊢
    refine Finsupp.ext fun q ↦ QuotientGroup.induction_on q fun g ↦ ?_
    rw [_root_.zero_apply]
    induction c using induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ =>
      rw [add_mul, coeff_add, Finsupp.mapDomain_add, _root_.add_apply, h₁, h₂, add_zero]
    | single x r => simp only [mapDomain_coeff_single_mul_apply, hb, _root_.zero_apply, mul_zero]

/-- An element lies in $`\mathfrak{J}_U` exactly when its coset function on $`G / U` vanishes. -/
@[simp]
theorem _root_.Subgroup.mem_cosetFunctionKer {A : Type*} [Semiring A] {U : Subgroup G}
    {b : MonoidAlgebra A G} :
    b ∈ U.cosetFunctionKer A ↔ Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ U) b.coeff = 0 :=
  Iff.rfl

/-- The differences $`\operatorname{single}(u, 1) - 1`, $`u \in U`, have vanishing coset function on
$`G / U`; over a ring they generate $`\mathfrak{J}_U`
({name (scope := "TauCeti.Algebra.MonoidAlgebra.Exactness")}`Subgroup.cosetFunctionKer_eq_span`). -/
theorem _root_.Subgroup.single_sub_one_mem_cosetFunctionKer {A : Type*} [Ring A]
    {U : Subgroup G} {u : G} (hu : u ∈ U) : single u (1 : A) - 1 ∈ U.cosetFunctionKer A := by
  simp [one_def, Finsupp.mapDomain_sub, QuotientGroup.mk_eq_one_iff.mpr hu]

end CosetFunctionKer

end MonoidAlgebra
