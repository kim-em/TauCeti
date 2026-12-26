/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RingTheory.RootsOfUnity.Basic
-- Non-public: eigenvectors for distinct eigenvalues are linearly independent.
import Mathlib.LinearAlgebra.Eigenspace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvectors of the three-cycle on the standard representation of $`S_3`

Let $`V_3 = \{(z_0, z_1, z_2) : z_0 + z_1 + z_2 = 0\}` be the standard representation
{name}`TauCeti.standardRepresentation` applied to $`k` and {lean}`Fin 3` of $`S_3`, and let
$`\tau = (0 1 2) = \operatorname{finRotate}(3)`. For a primitive cube root of unity $`\zeta` in the
field $`k`, the vector

$`v_{\zeta} = \delta_0 + \zeta^2 \delta_1 + \zeta \delta_2`

has coordinate sum $`1 + \zeta + \zeta^2 = 0`, so lies in $`V_3`, and
$`\tau v_{\zeta} = \zeta v_{\zeta}`. Eigenvectors for distinct primitive cube roots of unity are
linearly independent, so for a primitive cube root of unity $`\zeta` the vectors $`v_{\zeta}` and
$`v_{\zeta^2}` form an eigenbasis of $`\tau` on $`V_3`.

## Main definitions

* {forward}`TauCeti.symmetricGroupThreeEigenvector`: the vector $`v_{\zeta}`.

## Main results

* {forward}`TauCeti.standardRepresentation_finRotate_symmetricGroupThreeEigenvector`:
  $`\tau v_{\zeta} = \zeta v_{\zeta}`.
* {forward}`TauCeti.symmetricGroupThreeEigenvector_ne_zero`: $`v_{\zeta} \ne 0`.
* {forward}`TauCeti.linearIndependent_symmetricGroupThreeEigenvector`: $`v_{\zeta}` and
  $`v_{\zeta}'` are linearly independent for distinct primitive cube roots of unity $`\zeta` and
  $`\zeta'`.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {k : Type*} [Field k] {ζ : k}

/-- *The eigenvector $`v_{\zeta} = \delta_0 + \zeta^2 \delta_1 + \zeta \delta_2` of the three-cycle
$`(0\ 1\ 2)`* on the standard module of $`S_3`, for a primitive cube root of unity {lean}`ζ`. Its
coordinates sum to $`1 + \zeta^2 + \zeta = 0`. -/
noncomputable def symmetricGroupThreeEigenvector (hζ : IsPrimitiveRoot ζ 3) :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  ⟨single 0 1 + ζ ^ 2 • single 1 1 + ζ • single 2 1, by
    rw [toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker]
    simp only [← MonoidAlgebra.basis_apply, map_add, map_smul, Module.Basis.sumCoords_self_apply,
      smul_eq_mul, mul_one]
    linear_combination hζ.one_add_add_sq⟩

/-- The coordinates of $`v_{\zeta}`. -/
@[simp]
theorem coe_symmetricGroupThreeEigenvector (hζ : IsPrimitiveRoot ζ 3) :
    (symmetricGroupThreeEigenvector hζ : MonoidAlgebra k (Fin 3)) =
      single 0 1 + ζ ^ 2 • single 1 1 + ζ • single 2 1 :=
  (rfl)

/-- *$`\tau v_{\zeta} = \zeta v_{\zeta}`*: the three-cycle $`\tau = (0 1 2)` acts on $`v_{\zeta}` by
{lean}`ζ`. -/
@[simp]
theorem standardRepresentation_finRotate_symmetricGroupThreeEigenvector
    (hζ : IsPrimitiveRoot ζ 3) :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeEigenvector hζ) =
      ζ • symmetricGroupThreeEigenvector hζ := by
  rw [← toRepresentation_augmentationSubrepresentation,
    Subrepresentation.toRepresentation_apply_coe]
  simp only [coe_symmetricGroupThreeEigenvector, Submodule.coe_smul, map_add, map_smul,
    Representation.ofMulAction_single, Equiv.Perm.smul_def, finRotate_apply, Fin.isValue,
    Fin.reduceAdd]
  linear_combination (norm := module)
    hζ.pow_eq_one • (-(single 1 1) : MonoidAlgebra k (Fin 3))

/-- $`v_{\zeta}` is nonzero: its coefficient at $`0` is $`1`. -/
@[simp]
theorem symmetricGroupThreeEigenvector_ne_zero (hζ : IsPrimitiveRoot ζ 3) :
    symmetricGroupThreeEigenvector hζ ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : MonoidAlgebra k (Fin 3) => v.coeff 0) (Subtype.ext_iff.mp h)
  simp at h0

/-- $`v_{\zeta}` is an eigenvector of $`\tau = (0 1 2)` for the eigenvalue {lean}`ζ`. -/
private theorem hasEigenvector_symmetricGroupThreeEigenvector (hζ : IsPrimitiveRoot ζ 3) :
    Module.End.HasEigenvector (standardRepresentation k (Fin 3) (finRotate 3)) ζ
      (symmetricGroupThreeEigenvector hζ) :=
  ⟨Module.End.mem_eigenspace_iff.mpr
    (standardRepresentation_finRotate_symmetricGroupThreeEigenvector hζ),
    symmetricGroupThreeEigenvector_ne_zero hζ⟩

/-- *Eigenvectors of $`\tau` for distinct eigenvalues are linearly independent*: $`v_{\zeta}` and
$`v_{\zeta}'` are linearly independent for distinct primitive cube roots of unity {lean}`ζ` and
{lean}`ζ'`. -/
theorem linearIndependent_symmetricGroupThreeEigenvector (hζ : IsPrimitiveRoot ζ 3) {ζ' : k}
    (hζ' : IsPrimitiveRoot ζ' 3) (hne : ζ ≠ ζ') :
    LinearIndependent k
      ![symmetricGroupThreeEigenvector hζ, symmetricGroupThreeEigenvector hζ'] := by
  refine Module.End.eigenvectors_linearIndependent' _ ![ζ, ζ'] ?_ _ <|
    Fin.forall_fin_two.mpr ⟨hasEigenvector_symmetricGroupThreeEigenvector hζ,
      hasEigenvector_symmetricGroupThreeEigenvector hζ'⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end TauCeti
