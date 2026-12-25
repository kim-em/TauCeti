/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Indicators of residue fibres of matrices and their covariance

Let $`\iota`, a ring homomorphism from $`R` to $`L`, include an integral ring in an ambient ring and
$`\operatorname{red}`, a ring homomorphism from $`R` to $`S`, be a reduction. The pair
$`(b, a) \in \operatorname{GL} m R \times \operatorname{GL} n R` acts on functions of
$`X \in \operatorname{Matrix}(m, n, L)` by pulling back along $`X \mapsto b^{-1} X a` and
multiplying by $`\psi(\det b' / \det a')`, where $`b'` and $`a'` denote the reductions of $`b` and
$`a` by $`\operatorname{red}` throughout. It moves the indicator of the image under $`\iota` of the
fibre of $`\operatorname{red}` over $`P` to the indicator at $`b' P a'^{-1}`, times that character
value.

This is the split residue-matrix calculation behind the equivariance of the lower chain of theta
lifts, the source's equivariance lemma for the theta kernel in
[New/UpperBound/Objects/Rows.lean][Rows] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), and adapted from
TauCetiProject/TauCeti#50938 by sqrt-of-2.

## Main declarations

* {forward}`Matrix.residueMatrixAction` applied to ι: the action $`(b, a) \cdot X = b X a^{-1}`
  through $`\iota`.
* {forward}`Matrix.detRatio` applied to red: the character $`(b, a) \mapsto \det b' / \det a'` with
  values in $`S^x` ({forward}`Matrix.detRatio_apply`).
* {forward}`Matrix.residueMatrixRep` applied to ι, red and ψ: the twisted action, from
  {name}`Representation.funLeft`.
* {forward}`Matrix.residuePointDatum` applied to ι, red and P: the indicator of the image of the
  fibre over $`P`.
* {forward}`Matrix.residueMatrixRep_residuePointDatum`: the transport law $`P \mapsto b' P a'^{-1}`.
* {forward}`Matrix.residueMatrixRep_residuePointDatum_fromRows_one_zero`: the coordinate inclusion.

[Rows]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

namespace Matrix

variable {R S L k m n : Type*}

section Indicator

variable [Semiring R] [Semiring S] [Semiring L] [Zero k] [One k]

/-- The indicator of the image under {lean}`ι` of the fibre of {lean}`red` over {lean}`P`, extended
by zero: it is one at {lean}`X` if some $`Y` maps to {lean}`X` under {lean}`ι` and to {lean}`P`
under {lean}`red`, and zero otherwise. -/
def residuePointDatum (ι : R →+* L) (red : R →+* S) (P : Matrix m n S) (X : Matrix m n L) : k :=
  ((fun Y : Matrix m n R ↦ Y.map ι) '' {Y | Y.map red = P}).indicator (fun _ ↦ 1) X

/-- The value of the point datum, as an {tactic}`if`, for any decidability instance. -/
theorem residuePointDatum_apply (ι : R →+* L) (red : R →+* S) (P : Matrix m n S)
    (X : Matrix m n L) [Decidable (∃ Y : Matrix m n R, Y.map ι = X ∧ Y.map red = P)] :
    residuePointDatum (k := k) ι red P X =
      if ∃ Y : Matrix m n R, Y.map ι = X ∧ Y.map red = P then 1 else 0 := by
  classical
  simp only [residuePointDatum, Set.indicator, Set.mem_image, Set.mem_ofPred_eq, and_comm]

/-- The value of the point datum at an integral matrix, for an injective {lean}`ι`. -/
@[simp]
theorem residuePointDatum_apply_map (ι : R →+* L) (hι : Function.Injective ι) (red : R →+* S)
    (P : Matrix m n S) (Y : Matrix m n R) [Decidable (Y.map red = P)] :
    residuePointDatum (k := k) ι red P (Y.map ι) = if Y.map red = P then 1 else 0 := by
  rw [residuePointDatum, Set.indicator_image (Matrix.map_injective hι), Set.indicator_apply]
  simp

/-- The point datum vanishes outside the image of {lean}`ι`. -/
theorem residuePointDatum_eq_zero_of_notMem_range (ι : R →+* L) (red : R →+* S)
    (P : Matrix m n S) {X : Matrix m n L}
    (hX : X ∉ Set.range fun Y : Matrix m n R ↦ Y.map ι) :
    residuePointDatum (k := k) ι red P X = 0 :=
  Set.indicator_of_notMem (fun h ↦ hX (Set.image_subset_range _ _ h)) _

end Indicator

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R] [Semiring L]

/-- The action of {lean}`GL m R × GL n R` on $`m \times n` matrices over {lean}`L` through
{lean}`ι`: $`(b, a) \cdot X = b X a^{-1}`. -/
@[instance_reducible]
def residueMatrixAction (ι : R →+* L) : MulAction (GL m R × GL n R) (Matrix m n L) where
  smul g X := (g.1 : Matrix m m R).map ι * X * (↑g.2⁻¹ : Matrix n n R).map ι
  one_smul X := by
    -- unfold the scalar action just defined
    change ((1 : GL m R) : Matrix m m R).map ι * X * (↑(1 : GL n R)⁻¹ : Matrix n n R).map ι = X
    simp
  mul_smul g h X := by
    -- unfold the scalar action just defined
    change ((g * h).1 : Matrix m m R).map ι * X * (↑(g * h).2⁻¹ : Matrix n n R).map ι =
      (g.1 : Matrix m m R).map ι * ((h.1 : Matrix m m R).map ι * X *
        (↑h.2⁻¹ : Matrix n n R).map ι) * (↑g.2⁻¹ : Matrix n n R).map ι
    simp [Matrix.map_mul, Matrix.mul_assoc]

/-- The action {lean}`residueMatrixAction (m := m) (n := n) ι` of $`(b, a)` is
$`X \mapsto b X a^{-1}`. -/
@[simp]
theorem residueMatrixAction_smul (ι : R →+* L) (g : GL m R × GL n R) (X : Matrix m n L) :
    (letI := residueMatrixAction (m := m) (n := n) ι; g • X) =
      (g.1 : Matrix m m R).map ι * X * (↑g.2⁻¹ : Matrix n n R).map ι :=
  (rfl)

variable [CommRing S]

/-- The determinant ratio $`\det b' / \det a'` of a pair, after reduction by {lean}`red`. -/
def detRatio (red : R →+* S) : GL m R × GL n R →* Sˣ :=
  (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.fst _ _) /
    (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.snd _ _)

/-- The value of the determinant ratio: the unit $`\det b'` divided by the unit $`\det a'`. -/
theorem detRatio_apply (red : R →+* S) (b : GL m R) (a : GL n R) :
    detRatio red (b, a) = Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) b /
      Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) a :=
  (rfl)

variable [CommSemiring k]

/-- The determinant-twisted action of {lean}`GL m R × GL n R` on functions of an $`m \times n`
matrix over {lean}`L`: $`((b, a) \cdot f)(X) = \psi(\det b' / \det a') \cdot f(b^{-1}(X, a))`. -/
def residueMatrixRep (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) :
    Representation k (GL m R × GL n R) (Matrix m n L → k) :=
  letI := residueMatrixAction (m := m) (n := n) ι
  (Representation.ofLinearCharacter (ψ.comp (detRatio red)).toHomUnits).funLeft (Matrix m n L)

/-- Evaluation of the twisted action on a function. -/
@[simp]
theorem residueMatrixRep_apply (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (f : Matrix m n L → k) (X : Matrix m n L) :
    residueMatrixRep ι red ψ (b, a) f X =
      ψ (detRatio red (b, a)) * f ((↑b⁻¹ : Matrix m m R).map ι * X * (a : Matrix n n R).map ι) := by
  simp only [residueMatrixRep, Representation.funLeft_apply,
    Representation.ofLinearCharacter_apply, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply,
    residueMatrixAction_smul, Prod.fst_inv, Prod.snd_inv, inv_inv]

/-- The twisted action moves the point datum at {lean}`P` to the datum at $`b' P a'^{-1}`, times the
character of the determinant ratio. -/
@[simp]
theorem residueMatrixRep_residuePointDatum (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k)
    (b : GL m R) (a : GL n R) (P : Matrix m n S) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red
        ((b : Matrix m m R).map red * P * (↑a⁻¹ : Matrix n n R).map red) := by
  classical
  funext X
  simp only [residueMatrixRep_apply, Pi.smul_apply, smul_eq_mul, residuePointDatum_apply]
  refine congrArg _ (if_congr ⟨fun ⟨Y, hY, hP⟩ ↦ ⟨(b : Matrix m m R) * Y * (↑a⁻¹ : Matrix n n R),
    ?_, ?_⟩, fun ⟨Y, hY, hP⟩ ↦ ⟨(↑b⁻¹ : Matrix m m R) * Y * (a : Matrix n n R), ?_, ?_⟩⟩ rfl rfl)
  · simp only [Matrix.map_mul, hY]
    simpa using GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv
      (Units.map ι.mapMatrix.toMonoidHom b) (Units.map ι.mapMatrix.toMonoidHom a) X
  · simp only [Matrix.map_mul, hP]
  · simp only [Matrix.map_mul, hY]
  · simp only [Matrix.map_mul, hP]
    simpa using GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv
      (Units.map red.mapMatrix.toMonoidHom b)⁻¹ (Units.map red.mapMatrix.toMonoidHom a)⁻¹ P

/-- If $`b' P = P a'`, the twisted action of $`(b, a)` scales the point datum at {lean}`P` by the
character of the determinant ratio. -/
theorem residueMatrixRep_residuePointDatum_of_mul_eq (ι : R →+* L) (red : R →+* S)
    (ψ : Sˣ →* k) (b : GL m R) (a : GL n R) (P : Matrix m n S)
    (h : (b : Matrix m m R).map red * P = P * (a : Matrix n n R).map red) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red P) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red P := by
  rw [residueMatrixRep_residuePointDatum, h, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- When $`b'` is block upper triangular with first diagonal block $`a'`, the twisted action of
$`(b, a)` scales the point datum at the coordinate inclusion $`\operatorname{fromRows}(1, 0)` by the
character of the determinant ratio. -/
theorem residueMatrixRep_residuePointDatum_fromRows_one_zero {p : Type*} [Fintype p]
    [DecidableEq p] (ι : R →+* L) (red : R →+* S) (ψ : Sˣ →* k) (b : GL (n ⊕ p) R) (a : GL n R)
    (h₁₁ : ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red).toBlocks₁₁ = (a : Matrix n n R).map red)
    (h₂₁ : ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red).toBlocks₂₁ = 0) :
    residueMatrixRep ι red ψ (b, a) (residuePointDatum ι red (fromRows (1 : Matrix n n S) 0)) =
      ψ (detRatio red (b, a)) • residuePointDatum ι red (fromRows (1 : Matrix n n S) 0) := by
  apply residueMatrixRep_residuePointDatum_of_mul_eq
  conv_lhs => rw [← fromBlocks_toBlocks ((b : Matrix (n ⊕ p) (n ⊕ p) R).map red)]
  simp only [fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, h₁₁, h₂₁, Matrix.one_mul]

end Matrix
