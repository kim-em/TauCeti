/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of the real general linear group

Inverse transpose $`\theta(g) = (g^{-1})^T` is a Cartan involution of $`\operatorname{GL}_n` over
$`\mathbb{R}`. A complex point $`g` satisfies $`g = \theta(\operatorname{conj}(g))` exactly when
$`g^{-1} = (\operatorname{conj}(g))^T`, that is when $`g` is unitary, so the twisted real form of
$`\theta` is the compact unitary group $`U(n)`. Its real fixed points are the orthogonal group
$`O(n)` ({name}`TauCeti.GeneralLinear.toConv_comp_inverseTransposeCoordinateIso_eq_self_iff`), the
maximal compact subgroup of $`\operatorname{GL}_n(\mathbb{R})` that the symmetric space
$`\operatorname{GL}_n(\mathbb{R})/O(n)` is built from.

The identity is not a Cartan involution of $`\operatorname{GL}_n` for $`n \ne 0`: its twisted real
form is $`\operatorname{GL}_n` itself, and $`\operatorname{GL}_n(\mathbb{R})` is not compact.

## Main results

* {forward}`TauCeti.GeneralLinear.mem_twistedRealPoints_inverseTransposeCoordinateIso_iff`: the
  twisted real points of inverse transpose are the unitary matrices.
* {forward}`TauCeti.GeneralLinear.isCartanInvolution_inverseTransposeCoordinateIso`: inverse
  transpose is a Cartan involution of $`\operatorname{GL}_n` over $`\mathbb{R}`.
* {forward}`TauCeti.GeneralLinear.not_isCartanInvolution_refl`: the identity of
  $`\operatorname{GL}_n` over $`\mathbb{R}` is not a Cartan involution when $`n \ne 0`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, notes, version of 16 September 2017, §1,
  Example 1.17(b), p. 15.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

variable {n : ℕ}

/-- *The twisted real points of inverse transpose are the unitary matrices.* A complex point of
$`\operatorname{GL}_n` satisfies $`g = \theta(\operatorname{conj}(g))` for inverse transpose
$`\theta` exactly when its matrix is unitary. -/
theorem mem_twistedRealPoints_inverseTransposeCoordinateIso_iff
    (p : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints (inverseTransposeCoordinateIso ℝ n) ↔
      pointsMulEquiv n (toConv p) ∈ unitarySubgroup (GL (Fin n) ℂ) := by
  have hθ := pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso ℂ (toConv p)
  have hconj := pointToGeneralLinear_toConv_comp n (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (toConv p)
  rw [ofConv_toConv] at hθ hconj
  have hconj' : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (pointsMulEquiv n (toConv p)) =
      pointsMulEquiv n (toConv ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp p)) := by
    rw [pointsMulEquiv_apply, pointsMulEquiv_apply]
    exact hconj.symm
  rw [mem_twistedRealPoints_iff_comp_eq, mem_unitarySubgroup_GL_iff_inverseTranspose_eq, ← hθ,
    hconj', (pointsMulEquiv n).injective.eq_iff, toConv_injective.eq_iff]

/-- *Inverse transpose is a Cartan involution of $`\operatorname{GL}_n` over $`\mathbb{R}`*: its
twisted real form is the compact unitary group $`U(n)`. -/
theorem isCartanInvolution_inverseTransposeCoordinateIso :
    IsCartanInvolution (inverseTransposeCoordinateIso ℝ n) where
  hom_comp_self := inverseTransposeCoordinateIso_hom_comp_self
  isCompact := by
    have hcont : Continuous fun g : GL (Fin n) ℂ ↦
        (((pointsMulEquiv (R := ℝ) (A := ℂ) n).symm g).ofConv :
          coordinateHopfAlgebra ℝ n → ℂ) :=
      continuous_pi fun h ↦ (PointTopology.continuous_eval_ofConv h).comp <|
        (pointsContinuousMulEquiv (k := ℝ) (R := ℂ) n).symm.continuous.congr
          (pointsContinuousMulEquiv_symm_apply n)
    convert Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.image hcont using 1
    ext f
    simp only [Set.mem_image, mem_twistedRealPoints_inverseTransposeCoordinateIso_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, by simp⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨((pointsMulEquiv n).symm g).ofConv, by simpa using hg, rfl⟩

/-- *The identity is not a Cartan involution of $`\operatorname{GL}_n` over $`\mathbb{R}` when
$`n \ne 0`*: its twisted real form is $`\operatorname{GL}_n` itself, and
$`\operatorname{GL}_n(\mathbb{R})` is not compact, since the scalar matrices $`t \cdot 1` have
unbounded entries. -/
theorem not_isCartanInvolution_refl (hn : n ≠ 0) :
    ¬ IsCartanInvolution (Iso.refl (coordinateHopfAlgebra ℝ n)) := by
  rw [isCartanInvolution_refl_iff]
  intro hcompact
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let x := coordinateHopfAlgebraAlgEquiv ℝ n (coordinateRingMap ℝ n (MvPolynomial.X (i, i)))
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image (f := fun f : coordinateHopfAlgebra ℝ n → ℝ ↦ f x)
    (continuous_apply x).continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt b
  let t : ℝˣ := Units.mk0 ((m : ℝ) + 1) (by positivity)
  have hle := hb ⟨_, ⟨(generalLinearToPoint (R := ℝ) n (Matrix.GeneralLinearGroup.diagonal fun _ ↦
      t)).ofConv, rfl⟩, rfl⟩
  simp only [x, generalLinearToPoint_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply_apply,
      ↓reduceIte, t, Units.val_mk0] at hle
  linarith

end TauCeti.GeneralLinear
