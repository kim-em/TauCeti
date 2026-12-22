/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Fock
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Reductive.CompleteReducibility
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete reducibility for the general linear Lie algebra and its CAR module

The Killing form of $`\operatorname{gl}(n)` is degenerate on the scalar matrices, so Weyl's
complete-reducibility theorem does not apply to it directly. The reductive Lie algebra theorem
supplies complements when the centre acts by scalars. For $`\operatorname{gl}(n)`, this holds
whenever the identity matrix acts by a scalar.

The final section establishes complete reducibility of the left-regular CAR module. The
normal-ordered lift sends the identity matrix to the scalar $`(\operatorname{card} n)^2 / 2`; hence
the centre acts by scalars, and the CAR module is completely reducible.

## Main results

* {forward}`TauCeti.exists_isCompl_gl_of_forall_one_lie_eq_smul`: a finite-dimensional
  $`\operatorname{gl}(n)`-module on which the identity acts by a scalar has a complement to every
  Lie submodule.
* {forward}`TauCeti.complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul`: the
  corresponding complemented-lattice statement.
* {forward}`TauCeti.complementedLattice_lieSubmodule_car`: complete reducibility of the CAR module.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §6.3, for
  Weyl's complete-reducibility theorem.
* B. Kostant, _Clifford algebra analogue of the Hopf--Koszul--Samelson theorem_, Adv. Math. 125
  (1997), 275--350, for the left-regular Clifford module.
-/

public section

namespace TauCeti

open _root_.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### Complete reducibility for scalar-centre $`\operatorname{gl}(n)` modules -/

section GeneralLinear

variable {K : Type u} [Field K] [CharZero K]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {M : Type w} [AddCommGroup M] [Module K M]
variable [LieRingModule (Matrix n n K) M] [LieModule K (Matrix n n K) M]

/-- *Complete reducibility for a general-linear module with scalar centre.* Every Lie submodule
has a complement when the identity matrix acts by a scalar. -/
theorem exists_isCompl_gl_of_forall_one_lie_eq_smul [FiniteDimensional K M] {c : K}
    (hc : ∀ m : M, ⁅(1 : Matrix n n K), m⁆ = c • m)
    (N : LieSubmodule K (Matrix n n K) M) :
    ∃ N' : LieSubmodule K (Matrix n n K) M, IsCompl N N' := by
  apply exists_isCompl_of_forall_center_lie_eq_smul _ N
  intro z hz
  obtain ⟨r, rfl⟩ := mem_center_matrix_iff.mp hz
  exact ⟨r * c, fun m ↦ by rw [smul_lie, hc, smul_smul]⟩

variable (K n M) in
/-- The Lie-submodule lattice of a finite-dimensional $`\operatorname{gl}(n)`-module is complemented
when the identity matrix acts by a scalar. -/
theorem complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul
    [FiniteDimensional K M] {c : K}
    (hc : ∀ m : M, ⁅(1 : Matrix n n K), m⁆ = c • m) :
    ComplementedLattice (LieSubmodule K (Matrix n n K) M) :=
  ⟨exists_isCompl_gl_of_forall_one_lie_eq_smul hc⟩

end GeneralLinear

/-! ### The CAR module -/

section CAR

open scoped TauCeti

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [CharZero K]

variable (K n) in
/-- *The CAR module is completely reducible.* Its Lie-submodule lattice is complemented because
the normal-ordered action of the identity matrix is scalar. -/
theorem complementedLattice_lieSubmodule_car :
    ComplementedLattice
      (LieSubmodule K (Matrix n n K) (CliffordAlgebra (traceQuadraticForm K n))) :=
  complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul K n _
    CliffordAlgebra.car_one_lie_eq_smul

end CAR

end TauCeti
