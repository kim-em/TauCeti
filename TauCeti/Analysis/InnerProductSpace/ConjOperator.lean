/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating operators by a conjugate-linear isometric equivalence

For a conjugate-linear isometric equivalence $`e : E \mathrel{\simeq_{\ell i}^{\star}} F`, the map
$`A \mapsto e \circ A \circ e^{-1}` sends $`\mathbb{k}`-linear operators on $`E` to
$`\mathbb{k}`-linear operators on $`F`, because the two conjugate-linearities cancel. As a map of
operators it is itself a conjugate-linear isometric equivalence
({forward}`LinearIsometryEquiv.conjOperator`); it is unital and multiplicative, and between Hilbert
spaces it commutes with adjoints. This is the conjugate-linear counterpart of Mathlib's
{name}`LinearIsometryEquiv.conjStarAlgEquiv`. Examples are conjugation of operators by the
coordinatewise conjugation of an orthonormal basis and by the modular conjugation of a tracial GNS
space.

Composing with the adjoint, which is also conjugate linear and reverses products, turns a
$`\star`-representation $`\pi` of $`A` on $`E` into the _opposite representation_
$`b \mapsto e\, \pi(b)^\star e^{-1}` of $`A^{mop}` on $`F`, which is complex linear. For the real
structure $`J` of a spectral triple this is the right action $`b^\circ = J\, \pi(b^\star)\, J^{-1}`
of noncommutative geometry.

## Main definitions

* {forward}`LinearIsometryEquiv.conjOperator` applied to $`e`: the conjugate-linear isometric
  equivalence $`A \mapsto e \circ A \circ e^{-1}` of operator spaces.
* {forward}`LinearIsometryEquiv.oppositeRep` applied to $`e` and $`\pi`: the opposite
  representation $`b \mapsto e\, \pi(b)^\star e^{-1}`, a unital
  $`\star`-algebra homomorphism from $`A^{mop}` to the continuous
  $`\mathbb{k}`-linear operators on $`F`.

## Main statements

* {forward}`LinearIsometryEquiv.conjOperator_symm`: its inverse is conjugation by $`e^{-1}`.
* {forward}`LinearIsometryEquiv.conjOperator_one`, {forward}`LinearIsometryEquiv.conjOperator_mul`:
  it is unital and multiplicative.
* {forward}`LinearIsometryEquiv.conjOperator_algebraMap`: it sends the scalar operator $`c` to
  $`\operatorname{conj}(c)`.
* {forward}`LinearIsometryEquiv.conjOperator_star`: it commutes with adjoints.
* {forward}`LinearIsometryEquiv.commute_conjOperator_iff`: it preserves and reflects commutation.
-/

public section

open scoped InnerProductSpace

namespace LinearIsometryEquiv

section Normed

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- *Conjugation of operators by a conjugate-linear isometric equivalence*,
$`A \mapsto e \circ A \circ e^{-1}`. The two conjugate-linearities of {lean}`e` and $`e^{-1}`
cancel, so $`e \circ A \circ e^{-1}` is again {lean}`𝕜`-linear, and it has the norm of $`A` because
{lean}`e` is isometric. As a map of operators it is conjugate linear. -/
noncomputable def conjOperator (e : E ≃ₗᵢ⋆[𝕜] F) : (E →L[𝕜] E) ≃ₗᵢ⋆[𝕜] (F →L[𝕜] F) :=
  { e.toContinuousLinearEquiv.arrowCongrSL e.toContinuousLinearEquiv with
    norm_map' A := (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp e _).trans
      (A.opNorm_comp_linearIsometryEquiv e.symm) }

variable (e : E ≃ₗᵢ⋆[𝕜] F)

/-- The operator $`e \circ A \circ e^{-1}` acts by $`x \mapsto e(A(e^{-1}(x)))`. -/
@[simp]
theorem conjOperator_apply (A : E →L[𝕜] E) (x : F) :
    e.conjOperator A x = e (A (e.symm x)) :=
  (rfl)

/-- The inverse of conjugation by {lean}`e` is conjugation by $`e^{-1}`. -/
@[simp]
theorem conjOperator_symm : e.conjOperator.symm = e.symm.conjOperator :=
  (rfl)

/-- Conjugation by {lean}`e` fixes the identity operator. -/
@[simp]
theorem conjOperator_one : e.conjOperator 1 = 1 := by
  ext x
  simp

/-- Conjugation by {lean}`e` sends the scalar operator {lean}`c` to the scalar operator
$`\operatorname{conj}(c)`. -/
@[simp]
theorem conjOperator_algebraMap (c : 𝕜) :
    e.conjOperator (algebraMap 𝕜 (E →L[𝕜] E) c) = algebraMap 𝕜 (F →L[𝕜] F) (starRingEnd 𝕜 c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
    conjOperator_one]

/-- Conjugation by {lean}`e` is multiplicative. -/
@[simp]
theorem conjOperator_mul (A B : E →L[𝕜] E) :
    e.conjOperator (A * B) = e.conjOperator A * e.conjOperator B := by
  ext x
  simp

/-- Conjugation by {lean}`e` preserves and reflects commutation of operators. -/
@[simp]
theorem commute_conjOperator_iff {A B : E →L[𝕜] E} :
    Commute (e.conjOperator A) (e.conjOperator B) ↔ Commute A B := by
  simp only [Commute, SemiconjBy, ← conjOperator_mul, e.conjOperator.injective.eq_iff]

end Normed

section InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
  (e : E ≃ₗᵢ⋆[𝕜] F)

/-- Conjugation by {lean}`e` commutes with adjoints: $`e A^\star e^{-1} = (e A e^{-1})^\star`,
because {lean}`e` reverses the inner product. -/
@[simp]
theorem conjOperator_star (A : E →L[𝕜] E) :
    e.conjOperator (star A) = star (e.conjOperator A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have h (x y : E) : ⟪e x, e y⟫_𝕜 = ⟪y, x⟫_𝕜 :=
    (e.toLinearIsometry.inner_map_map_eq_conj x y).trans (inner_conj_symm y x)
  rw [conjOperator_apply, conjOperator_apply, ← e.apply_symm_apply v, h,
    ContinuousLinearMap.adjoint_inner_right, ← h, e.apply_symm_apply, e.symm_apply_apply]

variable {A : Type*} [Semiring A] [Algebra 𝕜 A] [Star A]

/-- The *opposite representation* $`b \mapsto e\, \pi(b)^\star e^{-1}` of a $`\star`-representation
{lean}`π` of {lean}`A` on {lean}`E`, transported by the conjugate-linear isometric equivalence
{lean}`e : E ≃ₗᵢ⋆[𝕜] F`. Taking adjoints and conjugating by {lean}`e` are both conjugate linear and
the adjoint reverses products, so this is a unital $`\star`-algebra homomorphism out of the opposite
algebra $`A^{mop}`. -/
noncomputable def oppositeRep (π : A →⋆ₐ[𝕜] E →L[𝕜] E) : Aᵐᵒᵖ →⋆ₐ[𝕜] F →L[𝕜] F where
  toFun b := e.conjOperator (star (π b.unop))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by simp [AlgHomClass.commutes, ← algebraMap_star_comm]
  map_star' b := by simp [map_star]

variable (π : A →⋆ₐ[𝕜] E →L[𝕜] E)

/-- The opposite representation is $`b \mapsto e\, \pi(b)^\star e^{-1}`. -/
theorem oppositeRep_apply (b : Aᵐᵒᵖ) :
    e.oppositeRep π b = e.conjOperator (star (π b.unop)) :=
  (rfl)

/-- The opposite representation acts by $`x \mapsto e(\pi(b)^\star(e^{-1}(x)))`. -/
@[simp]
theorem oppositeRep_apply_apply (b : Aᵐᵒᵖ) (x : F) :
    e.oppositeRep π b x = e (star (π b.unop) (e.symm x)) :=
  (rfl)

end InnerProduct

end LinearIsometryEquiv
