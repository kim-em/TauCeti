/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Vélu isogeny $`W \to W / \Phi`

Let $`W` be an elliptic curve over a field $`F` and $`\Phi` a finite subgroup of $`W(F)`. Vélu's
coordinates $`X = \operatorname{veluX}(W, \Phi)` and $`Y = \operatorname{veluY}(W, \Phi)` satisfy
the Weierstrass equation of the quotient curve $`\operatorname{veluCurve}(W, \Phi)` and generate the
field fixed by the translations in $`\Phi`
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation`). This file packages the
embedding of function fields sending the generic point of $`W / \Phi` to $`(X, Y)` as an isogeny

$`\operatorname{veluIsogeny}(W, \Phi) : W \to W / \Phi`,

and proves that it is the quotient map by $`\Phi`, in every characteristic, including when the
characteristic divides $`\#\Phi`:

* it has degree $`\#\Phi` and is separable, its function-field extension being the Galois extension
  $`F(W) / F(W)^{\Phi}`;
* its kernel is $`\Phi`;
* an isogeny $`\psi` out of $`W` factors through it, by a unique isogeny, exactly when
  $`\Phi \subseteq \ker \psi`.

Moreover the quotient curve is *elliptic*. Since $`\Phi` is killed by $`n = \#\Phi`, multiplication
by $`n` factors through the Vélu isogeny, so $`W / \Phi` is the source of an isogeny to the elliptic
curve $`W`, and such a source is elliptic ({name}`TauCeti.Isogeny.isElliptic`). No coefficient of
$`\operatorname{veluCurve}(W, \Phi)` is computed for this.

## Main definitions

* {forward}`WeierstrassCurve.Affine.veluIsogeny`: the isogeny $`W \to W / \Phi` given by Vélu's
  coordinates.

## Main results

* {forward}`WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX` and
  {forward}`WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY`: it pulls the coordinates of
  $`W / \Phi` back to Vélu's coordinates.
* {forward}`WeierstrassCurve.Affine.fieldRange_fieldPullback_veluIsogeny`: it pulls the function
  field of $`W / \Phi` back to the translation fixed field.
* {forward}`WeierstrassCurve.Affine.degree_veluIsogeny`: it has degree $`\#\Phi`.
* {forward}`WeierstrassCurve.Affine.isSeparable_veluIsogeny`: it is separable.
* {forward}`WeierstrassCurve.Affine.ker_veluIsogeny`: its kernel is $`\Phi`.
* {forward}`WeierstrassCurve.Affine.existsUnique_comp_veluIsogeny_eq_iff_le_ker`: the universal
  property of the quotient.
* {forward}`WeierstrassCurve.Affine.isElliptic_veluCurve`: the quotient curve is elliptic.

## References

* J. Vélu, _Isogénies entre courbes elliptiques_, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4.11, III.4.12 and
  III.4.13.
* S. Galbraith, _Mathematics of Public Key Cryptography_, §25.1.
-/

public section

open Polynomial TauCeti

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]

/-- *The Vélu isogeny* $`W \to W / \Phi`: the coordinate pullback sending the coordinates of the
quotient curve {lean}`veluCurve W Φ` to Vélu's coordinates {lean}`veluX W Φ` and {lean}`veluY W Φ`.
-/
noncomputable def veluIsogeny : Isogeny W (veluCurve W Φ).toAffine where
  pullback := (functionFieldLift (equation_veluX_veluY W Φ) (transcendental_veluX W Φ)).comp
    (IsScalarTower.toAlgHom F _ _)
  mapsInfinity := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
      (algebraMap F[X] (veluCurve W Φ).toAffine.CoordinateRing Polynomial.X) ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
      ← genericX_eq_algebraMap, functionFieldLift_genericX, infinityPlace_veluX,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

/-- The function-field pullback of the Vélu isogeny is the embedding of $`F(W / \Phi)` at Vélu's
coordinates. -/
theorem fieldPullback_veluIsogeny :
    (veluIsogeny W Φ).fieldPullback =
      functionFieldLift (equation_veluX_veluY W Φ) (transcendental_veluX W Φ) :=
  ((veluIsogeny W Φ).fieldPullback_unique _ fun _ ↦ rfl).symm

/-- The Vélu isogeny pulls the $`x`-coordinate of $`W / \Phi` back to Vélu's $`x`-coordinate. -/
@[simp]
theorem fieldPullback_veluIsogeny_genericX :
    (veluIsogeny W Φ).fieldPullback (veluCurve W Φ).toAffine.genericX = veluX W Φ := by
  rw [fieldPullback_veluIsogeny, functionFieldLift_genericX]

/-- The Vélu isogeny pulls the $`y`-coordinate of $`W / \Phi` back to Vélu's $`y`-coordinate. -/
@[simp]
theorem fieldPullback_veluIsogeny_genericY :
    (veluIsogeny W Φ).fieldPullback (veluCurve W Φ).toAffine.genericY = veluY W Φ := by
  rw [fieldPullback_veluIsogeny, functionFieldLift_genericY]

/-- *The Vélu isogeny pulls $`F(W / \Phi)` back to the translation fixed field* $`F(W)^{\Phi}`. -/
@[simp]
theorem fieldRange_fieldPullback_veluIsogeny :
    (veluIsogeny W Φ).fieldPullback.fieldRange = translationFixedField W Φ := by
  rw [fieldPullback_veluIsogeny, fieldRange_functionFieldLift_veluCurve]

/-- *The Vélu isogeny has degree $`\#\Phi`*, in every characteristic. -/
@[simp]
theorem degree_veluIsogeny : (veluIsogeny W Φ).degree = Nat.card Φ := by
  rw [Isogeny.degree_def, fieldRange_fieldPullback_veluIsogeny, finrank_translationFixedField]

/-- *The Vélu isogeny is separable*, even when the characteristic divides $`\#\Phi`: $`F(W)` is
Galois over the translation fixed field. -/
instance isSeparable_veluIsogeny :
    Algebra.IsSeparable (veluIsogeny W Φ).fieldPullback.fieldRange W.FunctionField := by
  rw [fieldRange_fieldPullback_veluIsogeny]
  infer_instance

/-- *The kernel of the Vélu isogeny is {lean}`Φ`.* -/
@[simp]
theorem ker_veluIsogeny : (veluIsogeny W Φ).ker = Φ := by
  rw [Isogeny.ker_def, fieldRange_fieldPullback_veluIsogeny,
    translationFixingSubgroup_translationFixedField]

/-- A point of finite order generates the kernel of an isogeny of that degree. -/
theorem exists_isogeny_degree_eq_addOrderOf_ker_eq_zmultiples
    (P : (W⁄F).toAffine.Point) (hP : 0 < addOrderOf P) :
    ∃ (W' : Affine F) (ι : Isogeny W W'),
      ι.degree = addOrderOf P ∧ ι.ker = AddSubgroup.zmultiples P := by
  have : Finite (AddSubgroup.zmultiples P) := (addOrderOf_pos_iff.mp hP).finite_zmultiples
  refine ⟨_, veluIsogeny W (AddSubgroup.zmultiples P), ?_, ker_veluIsogeny ..⟩
  rw [degree_veluIsogeny, Nat.card_zmultiples]

/-- *The universal property of the quotient by {lean}`Φ`* (Silverman III.4.11): an isogeny {lean}`ψ`
out of {lean}`W` factors as $`\chi \circ \operatorname{veluIsogeny}(W, \Phi)`, for a unique isogeny
$`\chi` out of $`W / \Phi`, exactly when its kernel contains {lean}`Φ`. -/
theorem existsUnique_comp_veluIsogeny_eq_iff_le_ker {W' : Affine F} (ψ : Isogeny W W') :
    (∃! χ : Isogeny (veluCurve W Φ).toAffine W', χ.comp (veluIsogeny W Φ) = ψ) ↔ Φ ≤ ψ.ker := by
  rw [Isogeny.existsUnique_comp_eq_iff_ker_le (by simp), ker_veluIsogeny]

/-- *The quotient curve $`W / \Phi` is elliptic*, over every field and in every characteristic. -/
instance isElliptic_veluCurve : (veluCurve W Φ).IsElliptic := by
  have hn : ((Nat.card Φ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hle : Φ ≤ (Isogeny.mulByIntIsogenyOfNeZero W hn).ker := fun P hP ↦ by
    rw [Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (G := Φ) (x := ⟨P, hP⟩))
  obtain ⟨χ, -, -⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W Φ _).mpr hle
  exact χ.isElliptic

end WeierstrassCurve.Affine

end
