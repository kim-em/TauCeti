/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Classification
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# The irreducible modules of $`\operatorname{gl}(2)` and $`\operatorname{gl}(1)`, concretely

The general theory of {name}`TauCeti.glIrreducible` describes $`L(\mu)` only through its highest
weight vector. In rank two everything can be read off the weight $`mu = (\mu_0, \mu_1)`, because
$`\operatorname{gl}(2)` is $`\operatorname{sl}(2)` together with the scalar matrices: $`\mu` is
dominant exactly when $`n = \mu_0 - \mu_1` is a natural number, $`L(\mu)` restricts to the standard
module $`V(n)` of $`\operatorname{sl}(2)`, so it has dimension $`n + 1`, and the identity matrix
acts by $`\mu_0 + \mu_1`. These two numbers determine the module: the pair $`(n, \mu_0 + \mu_1)` and
the weight $`\mu` are two coordinates for the same thing. The trace-form Casimir acts by
$`\mu_0 (\mu_0 + 1) + \mu_1 (\mu_1 - 1)`.

Rank one is the degenerate case. Every $`\mu \colon \operatorname{Fin}(1) \to K` is dominant,
$`L(\mu)` is a line on which a matrix $`(a)` acts by $`a \cdot \operatorname{mu}(0)`, and the entry
$`\operatorname{mu}(0)` is free. The central direction of $`\operatorname{gl}(n)` thus shows up
already here, and is not constrained to be integral, in contrast with the group-level weights
{lean}`TauCeti.DominantWeight 1`, which only see the integers.

## Main results

* {forward}`TauCeti.existsUnique_natCast_sub_and_nonempty_lieModuleEquiv_glIrreducible_fin_two`: the
  classification of the irreducibles of $`\operatorname{gl}(2)` by the pairs $`(\mu_0, \mu_1)` with
  $`\mu_0 - \mu_1` a natural number, which is dominance in rank two
  ({name}`TauCeti.isGlDominantIntegral_fin_two_iff`).
* {forward}`TauCeti.IsGlHighestWeightVector.hasPrimitiveVectorWith`: a highest weight vector of
  weight $`(\mu_0, \mu_1)` for $`\operatorname{gl}(2)` is a primitive vector of weight
  $`\mu_0 - \mu_1` for the standard triple of $`\operatorname{sl}(2)`.
* {forward}`TauCeti.nonempty_lieModuleEquiv_glIrreducible_sl2Std` and
  {forward}`TauCeti.finrank_glIrreducible_fin_two`: when $`\mu_0 - \mu_1 = n` is a natural number,
  $`L(\mu)` restricts to $`V(n)` and has dimension $`n + 1`.
* {forward}`TauCeti.one_lie_glIrreducible_fin_two` and
  {forward}`TauCeti.representation_glCasimir_glIrreducible_fin_two`: the scalars by which the
  identity matrix and the trace-form Casimir act.
* {forward}`TauCeti.nonempty_lieModuleEquiv_glIrreducible_of_sl2Std`: conversely, a
  $`\operatorname{gl}(2)`-module restricting to $`V(n)` with the identity acting by the matching
  scalar is $`L(\mu)`.
* {forward}`TauCeti.lie_glIrreducible_fin_one` and {forward}`TauCeti.finrank_glIrreducible_fin_one`:
  $`L(\mu)` for $`\operatorname{gl}(1)` is a line with the evident action.
* {forward}`TauCeti.exists_isGlDominantIntegral_fin_one_forall_dominantWeight_ne`:
  $`\operatorname{gl}(1)` has a dominant weight coming from no group-level dominant weight.

## References

* R. Goodman, N. R. Wallach, _Symmetry, Representations, and Invariants_, GTM 255, §5.5.
-/

public section

namespace TauCeti

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Primitive

variable {R : Type*} [CommRing R] [Nontrivial R]
variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix (Fin 2) (Fin 2) R) M]

/-- A highest weight vector of weight $`(\mu_0, \mu_1)` for $`\operatorname{gl}(2)` is a primitive
vector of weight $`\mu_0 - \mu_1` for the standard $`sl_2` triple of
{lean}`LieAlgebra.SpecialLinear.sl (Fin 2) R`. -/
theorem IsGlHighestWeightVector.hasPrimitiveVectorWith {mu : Fin 2 → R} {v : M}
    (hv : IsGlHighestWeightVector mu v) :
    (isSl2Triple_single (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith
      v (mu 0 - mu 1) where
  ne_zero := hv.ne_zero
  lie_h := by
    rw [LieSubalgebra.coe_bracket_of_module, LieAlgebra.SpecialLinear.val_singleSubSingle, sub_lie,
      hv.lie_single_self_eq_smul, hv.lie_single_self_eq_smul, sub_smul]
  lie_e := by
    rw [LieSubalgebra.coe_bracket_of_module]
    exact hv.lie_single_eq_zero Fin.zero_lt_one

end Primitive

section FinTwo

variable {K : Type u} [Field K] [CharZero K]

section Module

variable {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin 2) (Fin 2) K) M] [LieModule K (Matrix (Fin 2) (Fin 2) K) M]

variable (M) in
/-- *The classification of the irreducibles of $`\operatorname{gl}(2)`.* Over a field of
characteristic zero, a finite-dimensional irreducible $`\operatorname{gl}(2)`-module on which the
diagonal Cartan subalgebra acts triangularizably is $`L(\mu)` for exactly one pair
$`mu = (\mu_0, \mu_1)` with $`\mu_0 - \mu_1` a natural number. -/
theorem existsUnique_natCast_sub_and_nonempty_lieModuleEquiv_glIrreducible_fin_two
    [FiniteDimensional K M] [LieModule.IsIrreducible K (Matrix (Fin 2) (Fin 2) K) M]
    [LieModule.IsTriangularizable K (diagonalCartan K (Fin 2)) M] :
    ∃! mu : Fin 2 → K, (∃ n : ℕ, mu 0 - mu 1 = n) ∧
      Nonempty (M ≃ₗ⁅K, Matrix (Fin 2) (Fin 2) K⁆ glIrreducible 2 mu) := by
  simpa only [isGlDominantIntegral_fin_two_iff] using
    existsUnique_isGlDominantIntegral_and_nonempty_lieModuleEquiv_glIrreducible (K := K) (N := 2) M

variable [LieModule.IsIrreducible K (Matrix (Fin 2) (Fin 2) K) M] {mu : Fin 2 → K} {v : M} {n : ℕ}

/-- *An irreducible $`\operatorname{gl}(2)`-module with highest weight $`(\mu_0, \mu_1)`, where
$`\mu_0 - \mu_1 = n` is a natural number, restricts to $`V(n)`.* The module is not assumed
finite-dimensional: for such a weight that is a consequence of the classification
{name}`TauCeti.nonempty_lieModuleEquiv_glIrreducible`. -/
theorem nonempty_lieModuleEquiv_sl2Std_of_isGlHighestWeightVector
    (hv : IsGlHighestWeightVector mu v) (hn : mu 0 - mu 1 = n) :
    Nonempty (M ≃ₗ⁅K, LieAlgebra.SpecialLinear.sl (Fin 2) K⁆ Sl2Std K n) := by
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_glIrreducible
    (isGlDominantIntegral_fin_two_iff.mpr ⟨n, hn⟩) hv
  have : IsNoetherian K M := isNoetherian_of_linearEquiv e.symm.toLinearEquiv
  have htop := toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have := isIrreducible_restrict_sl_of_isGlHighestWeightVector
    (fun h => Nat.cast_ne_zero.mpr h) hv
  have := (isIrreducible_iff_of_eq_top (M := M) htop).2 inferInstance
  exact ⟨lieModuleEquivOfEqTop htop (Sl2Std.lieModuleEquiv (hn ▸ hv.hasPrimitiveVectorWith))⟩

/-- *An irreducible $`\operatorname{gl}(2)`-module with highest weight $`(\mu_0, \mu_1)`, where
$`\mu_0 - \mu_1 = n` is a natural number, has dimension $`n + 1`.* The module is not assumed
finite-dimensional: for such a weight that is a consequence of the classification
{name}`TauCeti.nonempty_lieModuleEquiv_glIrreducible`. -/
theorem finrank_eq_add_one_of_isGlHighestWeightVector_fin_two
    (hv : IsGlHighestWeightVector mu v) (hn : mu 0 - mu 1 = n) :
    finrank K M = n + 1 := by
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_sl2Std_of_isGlHighestWeightVector hv hn
  exact e.toLinearEquiv.finrank_eq.trans Sl2Std.finrank_eq

end Module

variable {mu : Fin 2 → K} {n : ℕ}

/-- *$`L(\mu_0, \mu_1)` restricts to $`V(n)` on $`\operatorname{sl}(2)`, where $`\mu_0 - \mu_1 = n`
is a natural number.* -/
theorem nonempty_lieModuleEquiv_glIrreducible_sl2Std (hn : mu 0 - mu 1 = n) :
    Nonempty (glIrreducible 2 mu ≃ₗ⁅K, LieAlgebra.SpecialLinear.sl (Fin 2) K⁆ Sl2Std K n) :=
  have hmu := isGlDominantIntegral_fin_two_iff.mpr ⟨n, hn⟩
  let _ := isIrreducible_glIrreducible hmu
  nonempty_lieModuleEquiv_sl2Std_of_isGlHighestWeightVector
    (isGlHighestWeightVector_glIrreducibleGenerator hmu) hn

/-- *$`L(\mu_0, \mu_1)` has dimension $`n + 1`, where $`\mu_0 - \mu_1 = n` is a natural number.* -/
theorem finrank_glIrreducible_fin_two (hn : mu 0 - mu 1 = n) :
    finrank K (glIrreducible 2 mu) = n + 1 :=
  have hmu := isGlDominantIntegral_fin_two_iff.mpr ⟨n, hn⟩
  let _ := isIrreducible_glIrreducible hmu
  finrank_eq_add_one_of_isGlHighestWeightVector_fin_two
    (isGlHighestWeightVector_glIrreducibleGenerator hmu) hn

/-- *The identity matrix acts on $`L(\mu_0, \mu_1)` by $`\mu_0 + \mu_1`.* -/
@[simp]
theorem one_lie_glIrreducible_fin_two (hmu : IsGlDominantIntegral mu) (x : glIrreducible 2 mu) :
    ⁅(1 : Matrix (Fin 2) (Fin 2) K), x⁆ = (mu 0 + mu 1) • x := by
  rw [one_lie_glIrreducible_eq_smul hmu, Fin.sum_univ_two]

/-- *The trace-form Casimir acts on $`L(\mu_0, \mu_1)` by $`\mu_0 (\mu_0 + 1) + \mu_1 (\mu_1 - 1)`.*
-/
@[simp]
theorem representation_glCasimir_glIrreducible_fin_two (hmu : IsGlDominantIntegral mu)
    (x : glIrreducible 2 mu) :
    UniversalEnvelopingAlgebra.representation K (Matrix (Fin 2) (Fin 2) K) (glIrreducible 2 mu)
        (glCasimir K (Fin 2)) x =
      (mu 0 * (mu 0 + 1) + mu 1 * (mu 1 - 1)) • x := by
  rw [glCasimir_smul_of_isGlHighestWeightVector_of_lieSpan_eq_top K
    (isGlHighestWeightVector_glIrreducibleGenerator hmu)
    (lieSpan_glIrreducibleGenerator_eq_top hmu) x, Fin.sum_univ_two]
  congr 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- *The restriction to $`\operatorname{sl}(2)` and the central scalar determine a
$`\operatorname{gl}(2)`-module.* A module restricting to $`V(n)` on which the identity matrix acts
by $`\mu_0 + \mu_1`, where $`\mu_0 - \mu_1 = n`, is $`L(\mu_0, \mu_1)`. -/
theorem nonempty_lieModuleEquiv_glIrreducible_of_sl2Std {M : Type u} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin 2) (Fin 2) K) M] [LieModule K (Matrix (Fin 2) (Fin 2) K) M]
    (hn : mu 0 - mu 1 = n)
    (hM : ∀ x : M, ⁅(1 : Matrix (Fin 2) (Fin 2) K), x⁆ = (mu 0 + mu 1) • x)
    (e : Nonempty (M ≃ₗ⁅K, LieAlgebra.SpecialLinear.sl (Fin 2) K⁆ Sl2Std K n)) :
    Nonempty (M ≃ₗ⁅K, Matrix (Fin 2) (Fin 2) K⁆ glIrreducible 2 mu) := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_lieModuleEquiv_glIrreducible_sl2Std hn
  exact gl_equiv_of_sl_equiv_of_central_scalar (fun h => Nat.cast_ne_zero.mpr h) _ hM
    (one_lie_glIrreducible_fin_two (isGlDominantIntegral_fin_two_iff.mpr ⟨n, hn⟩))
    ⟨e.trans e'.symm⟩

end FinTwo

section FinOne

variable {K : Type u} [Field K] [CharZero K]

/-- *A matrix $`(a)` acts on $`L(\mu)` for $`\operatorname{gl}(1)` by $`a \cdot \mu`.* Every $`\mu`
is dominant, and a matrix over a one-element index type is a scalar multiple of the identity. -/
@[simp]
theorem lie_glIrreducible_fin_one (mu : Fin 1 → K) (A : Matrix (Fin 1) (Fin 1) K)
    (x : glIrreducible 1 mu) : ⁅A, x⁆ = (A 0 0 * mu 0) • x := by
  have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [congrArg (⁅·, x⁆) hA, smul_lie,
    one_lie_glIrreducible_eq_smul (isGlDominantIntegral_of_le_one le_rfl mu), Fin.sum_univ_one,
    smul_smul]

/-- *$`L(\mu)` for $`\operatorname{gl}(1)` is a line*, for every $`\mu`. -/
@[simp]
theorem finrank_glIrreducible_fin_one (mu : Fin 1 → K) : finrank K (glIrreducible 1 mu) = 1 := by
  -- The line through the generator is a Lie submodule, and the generator generates.
  have hmu := isGlDominantIntegral_of_le_one le_rfl mu
  refine (finrank_eq_one_iff_of_ne_zero' _
    (isGlHighestWeightVector_glIrreducibleGenerator hmu).ne_zero).mpr fun w => ?_
  let P : LieSubmodule K (Matrix (Fin 1) (Fin 1) K) (glIrreducible 1 mu) :=
    { K ∙ glIrreducibleGenerator 1 mu with
      lie_mem := fun {A y} hy => by
        rw [lie_glIrreducible_fin_one]
        exact Submodule.smul_mem _ _ hy }
  have hP : LieSubmodule.lieSpan K (Matrix (Fin 1) (Fin 1) K) {glIrreducibleGenerator 1 mu} ≤ P :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton_self _))
  rw [lieSpan_glIrreducibleGenerator_eq_top hmu] at hP
  exact Submodule.mem_span_singleton.mp (hP (LieSubmodule.mem_top w))

/-- *$`\operatorname{gl}(1)` has a dominant weight coming from no group-level dominant weight*:
every weight of $`\operatorname{gl}(1)` is dominant, including those with a non-integral entry,
while {lean}`TauCeti.DominantWeight 1` only sees the integers. The half-integer staircase is a
witness. -/
theorem exists_isGlDominantIntegral_fin_one_forall_dominantWeight_ne :
    ∃ mu : Fin 1 → ℚ, IsGlDominantIntegral mu ∧
      ∀ l : DominantWeight 1, mu ≠ fun i => (l.val i : ℚ) :=
  ⟨glStaircase 1, isGlDominantIntegral_glStaircase 1, fun l h =>
    glStaircase_ne_intCast 0 (l.val 0) (congrFun h 0)⟩

end FinOne

end TauCeti
