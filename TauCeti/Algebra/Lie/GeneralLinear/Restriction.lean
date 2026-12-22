/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Lie.Weights.Central
import TauCeti.Data.Fintype.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting representations between $`\operatorname{gl}(n)` and $`\operatorname{sl}(n)`

As soon as the rank is invertible in the field of scalars, $`\operatorname{gl}(n)` is the sum of
$`\operatorname{sl}(n)` and the scalar matrices. This file uses that decomposition in both
directions needed by highest-weight theory: an irreducible $`\operatorname{gl}(n)` module stays
irreducible on restriction to $`\operatorname{sl}(n)`, and an equivalence of
$`\operatorname{sl}(n)`-modules upgrades to an equivalence of $`\operatorname{gl}(n)`-modules when
the identity matrix acts by the same scalar on both modules.

The invertibility is asked for as $`n \ne 0 \to (n : K) \ne 0`, which is what the decomposition
needs and no more: for positive rank it is supplied by
{name}`TauCeti.isCompl_center_derivedSeries_one_matrix`, while in rank zero every matrix is zero and
nothing is needed. Characteristic zero is one way to have it, and the results stated over such a
field discharge it themselves.

## Main results

* {forward}`TauCeti.isIrreducible_restrict_sl_of_forall_one_lie_eq_smul`: restriction of an
  irreducible $`\operatorname{gl}(n)` module to $`\operatorname{sl}(n)` is irreducible as soon as
  the identity matrix acts by a scalar, and
  {forward}`TauCeti.isIrreducible_restrict_sl_of_isGlHighestWeightVector` reads that scalar off a
  highest weight vector.
* {forward}`TauCeti.isIrreducible_restrict_sl`: over an algebraically closed field Schur's lemma
  supplies that scalar, so a finite-dimensional irreducible $`\operatorname{gl}(n)` module restricts
  irreducibly.
* {forward}`TauCeti.gl_equiv_of_sl_equiv_of_central_scalar`: an $`\operatorname{sl}(n)`-module
  equivalence between two modules with the same scalar action of the identity matrix is a
  $`\operatorname{gl}(n)`-module equivalence.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Restriction

variable {K : Type*} [Field K]
variable {n : ℕ} {M : Type u} [AddCommGroup M] [Module K M]
variable [LieRingModule (Matrix (Fin n) (Fin n) K) M]
  [LieModule K (Matrix (Fin n) (Fin n) K) M]
  [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]

private theorem sup_center_eq_top (hn : n ≠ 0 → (n : K) ≠ 0) :
    (LieAlgebra.SpecialLinear.sl (Fin n) K).toSubmodule ⊔
      (LieAlgebra.center K (Matrix (Fin n) (Fin n) K)).toSubmodule = ⊤ := by
  apply top_unique
  intro A _
  obtain ⟨X, r, hA⟩ := exists_sl_add_smul_one_eq (n := Fin n)
    (isUnit_card_fin hn) A
  refine Submodule.mem_sup.mpr ⟨X, X.property, r • 1, ?_, hA⟩
  rw [LieSubmodule.mem_toSubmodule]
  exact mem_center_matrix_iff.mpr ⟨r, rfl⟩

/-- An irreducible representation of $`\operatorname{gl}(n)` on which the identity matrix acts by a
*given* scalar stays irreducible after restriction to $`\operatorname{sl}(n)`: the scalars are
exactly what the centre contributes, and, the rank being invertible, $`\operatorname{gl}(n)` is the
sum of $`\operatorname{sl}(n)` and the scalar matrices. Neither algebraic closedness nor
finite-dimensionality nor characteristic zero is needed, the first two being what
{forward}`TauCeti.isIrreducible_restrict_sl` uses to produce the scalar. -/
theorem isIrreducible_restrict_sl_of_forall_one_lie_eq_smul {c : K}
    (hn : n ≠ 0 → (n : K) ≠ 0)
    (hc : ∀ m : M, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m) :
    LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin n) K) M := by
  refine isIrreducible_of_sup_center_eq_top_of_forall_exists_lie_eq_smul K
    (Matrix (Fin n) (Fin n) K) M _ (sup_center_eq_top hn) fun z => ?_
  obtain ⟨r, hr⟩ := mem_center_matrix_iff.mp z.property
  exact ⟨r * c, fun m => by rw [hr, smul_lie, hc, smul_smul]⟩

/-- *An irreducible $`\operatorname{gl}(n)` module carrying a highest weight vector stays
irreducible on restriction to $`\operatorname{sl}(n)`*: by
{name}`TauCeti.forall_one_lie_eq_sum_smul_of_isGlHighestWeightVector` the identity matrix acts by
the sum of the entries of that weight, which is the scalar
{name}`TauCeti.isIrreducible_restrict_sl_of_forall_one_lie_eq_smul` asks for. Reading the scalar off
the vector is what lets this hold over any field in which the rank is invertible. -/
theorem isIrreducible_restrict_sl_of_isGlHighestWeightVector {mu : Fin n → K} {v : M}
    (hn : n ≠ 0 → (n : K) ≠ 0) (hv : IsGlHighestWeightVector mu v) :
    LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin n) K) M :=
  isIrreducible_restrict_sl_of_forall_one_lie_eq_smul hn
    (forall_one_lie_eq_sum_smul_of_isGlHighestWeightVector hv)

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K M]

/-- A finite-dimensional irreducible representation of $`\operatorname{gl}(n)` over an algebraically
closed characteristic-zero field stays irreducible after restriction to $`\operatorname{sl}(n)`:
Schur's lemma makes the identity matrix act by a scalar, and
{name}`TauCeti.isIrreducible_restrict_sl_of_forall_one_lie_eq_smul` does the rest. -/
theorem isIrreducible_restrict_sl :
    LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin n) K) M := by
  obtain ⟨c, hc⟩ := exists_forall_lie_eq_smul K (Matrix (Fin n) (Fin n) K) M
    ⟨1, one_mem_center_matrix K (Fin n)⟩
  exact isIrreducible_restrict_sl_of_forall_one_lie_eq_smul
    (fun hn => Nat.cast_ne_zero.mpr hn) hc

end Restriction

section Upgrade

variable {K : Type*} [Field K]
variable {n : ℕ} {M M' : Type u}
variable [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M]
  [LieModule K (Matrix (Fin n) (Fin n) K) M]
variable [AddCommGroup M'] [Module K M']
  [LieRingModule (Matrix (Fin n) (Fin n) K) M']
  [LieModule K (Matrix (Fin n) (Fin n) K) M']

/-- An equivalence of $`\operatorname{sl}(n)`-modules upgrades to an equivalence of
$`\operatorname{gl}(n)`-modules when the identity matrix acts by the same scalar on both modules,
the rank being invertible. No irreducibility or finite-dimensionality is needed. -/
theorem gl_equiv_of_sl_equiv_of_central_scalar (hn : n ≠ 0 → (n : K) ≠ 0) (c : K)
    (hM : ∀ m : M, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (hM' : ∀ m : M', ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (e : Nonempty (M ≃ₗ⁅K, LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M')) :
    Nonempty (M ≃ₗ⁅K, Matrix (Fin n) (Fin n) K⁆ M') := by
  obtain ⟨e⟩ := e
  refine ⟨{ e.toLinearEquiv with map_lie' := ?_ }⟩
  intro A m
  -- The anonymous constructor exposes its `toFun` only after the bundled linear equivalence is
  -- unfolded; the restricted `sl n` action is then definitionally the ambient matrix action.
  change e ⁅A, m⁆ = ⁅A, e m⁆
  obtain ⟨X, r, hA⟩ := exists_sl_add_smul_one_eq (n := Fin n)
    (isUnit_card_fin hn) A
  have hXaction :
      e ⁅(X : Matrix (Fin n) (Fin n) K), m⁆ = ⁅(X : Matrix (Fin n) (Fin n) K), e m⁆ := by
    simpa only [LieSubalgebra.coe_bracket_of_module, LieModuleEquiv.coe_toLieModuleHom]
      using e.map_lie X m
  simp only [← hA, add_lie, map_add, hXaction, smul_lie, hM, hM', map_smul]

end Upgrade

end TauCeti
