/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Discrete
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import TauCeti.Algebra.Group.Action.SemiconjBy
import scripts.DocRoles

set_option doc.verso true

/-!
# The rotation C⋆-algebras

For a real number $`\theta`, the integers act on the C⋆-algebra {lean}`C(Circle, ℂ)` of continuous
functions on the unit circle by rotation through the angle $`2\pi\theta`: the generator sends
$`f` to $`z \mapsto f(e^{2\pi i\theta} z)` ({forward}`TauCeti.RotationAlgebra.action`). This is
the pullback of the rotation action {name}`TauCeti.CStarAction.rotation` of the real line along
$`n \mapsto -2\pi\theta n`. The *rotation C⋆-algebra*
$`A_\theta = C(S^1, \mathbb{C}) \rtimes \mathbb{Z}` is the full crossed product of this action,
for counting measure on {lean}`ℤ` ({forward}`TauCeti.RotationAlgebra` of $`\theta`). As a crossed
product by a discrete group with unital coefficients, it is a unital C⋆-algebra.

It contains two unitaries: $`U_1`, the coordinate function $`z \mapsto z` of the coefficient
algebra, and $`U_2`, the canonical unitary of the generator of {lean}`ℤ`. Covariance of the
crossed product turns the eigenvalue equation $`\alpha(z) = e^{2\pi i\theta} z` of the coordinate
into the defining relation $`U_2 U_1 = e^{2\pi i\theta} U_1 U_2`
({forward}`TauCeti.RotationAlgebra.U₂_mul_U₁`).

The rotation algebra is the *universal C⋆-algebra of this relation*, for every $`\theta`, rational
or not ({forward}`TauCeti.RotationAlgebra.lift`): for unitaries $`V` and $`U` of a unital
C⋆-algebra $`B` with $`U V = e^{2\pi i\theta} V U` there is exactly one unital ⋆-homomorphism
$`A_\theta \to B` sending $`U_1` to $`V` and $`U_2` to $`U`. It is integrated from a covariant
pair: the continuous functional calculus of $`V` represents {lean}`C(Circle, ℂ)`, and conjugation
by $`U` implements the rotation because it multiplies $`V` by $`e^{2\pi i\theta}`, so
$`U^n f(V) U^{-n} = f(e^{2\pi i\theta n} V)`.

The smooth noncommutative torus
{name (scope := "TauCeti.NoncommutativeGeometry.SmoothTorus.Basic")}`TauCeti.SmoothNoncommutativeTorus`
of $`\theta` is the algebra of rapidly decreasing Fourier series in two unitaries with the same
relation.

## Main definitions

* {forward}`TauCeti.RotationAlgebra.action` of $`\theta`: the action of {lean}`ℤ` on
  {lean}`C(Circle, ℂ)` by rotation through $`2\pi\theta`.
* {forward}`TauCeti.RotationAlgebra` of $`\theta`: the rotation C⋆-algebra
  $`A_\theta = C(S^1, \mathbb{C}) \rtimes \mathbb{Z}`.
* {forward}`TauCeti.RotationAlgebra.U₁`, {forward}`TauCeti.RotationAlgebra.U₂`: its unitary
  generators.
* {forward}`TauCeti.RotationAlgebra.lift`: the universal property.

## Main statements

* {forward}`TauCeti.RotationAlgebra.U₂_mul_U₁` and
  {forward}`TauCeti.RotationAlgebra.U₂_mul_U₁_mul_star_U₂`:
  $`U_2 U_1 = e^{2\pi i\theta} U_1 U_2`, equivalently $`U_2 U_1 U_2^\star = e^{2\pi i\theta} U_1`.
* {forward}`TauCeti.RotationAlgebra.starAlgHom_ext`: unital ⋆-homomorphisms out of $`A_\theta` are
  determined by their values on $`U_1` and $`U_2`.
* {forward}`TauCeti.RotationAlgebra.lift_U₁`, {forward}`TauCeti.RotationAlgebra.lift_U₂`: the
  ⋆-homomorphism integrating a pair of unitaries sends $`U_1` and $`U_2` to them.
* {forward}`TauCeti.RotationAlgebra.lift_coefficient`,
  {forward}`TauCeti.RotationAlgebra.lift_groupUnitary`: its values on the coefficients and on the
  canonical unitaries, the powers of $`U_2`.

## References

* M. A. Rieffel, _C⋆-algebras associated with irrational rotations_, Pacific J. Math. 93 (1981),
  415–429.
* K. R. Davidson, _C⋆-Algebras by Example_, Fields Institute Monographs 6, AMS (1996), Chapter VI
  (the rotation algebras as crossed products $`C(\mathbb{T}) \rtimes \mathbb{Z}` and their
  universal property).
* Dana Williams, _Crossed Products of C⋆-Algebras_, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory
open scoped Real FourierTransform CStarAlgebra

namespace TauCeti

namespace RotationAlgebra

/-- The continuous homomorphism $`n \mapsto -2\pi\theta n` from $`\mathbb{Z}` to $`\mathbb{R}`,
written multiplicatively. -/
private def angleHom (θ : ℝ) : ContinuousMonoidHom (Multiplicative ℤ) (Multiplicative ℝ) where
  toMonoidHom := AddMonoidHom.toMultiplicative (zmultiplesHom ℝ (-(2 * π * θ)))
  continuous_toFun := continuous_of_discreteTopology

private theorem toAdd_angleHom (θ : ℝ) (n : Multiplicative ℤ) :
    (angleHom θ n).toAdd = -(2 * π * θ) * n.toAdd := by
  -- `angleHom θ` is a structure literal, which no Mathlib lemma evaluates, so unfold it to its
  -- underlying monoid homomorphism and evaluate that with the `toMultiplicative` and
  -- `zmultiplesHom` lemmas.
  change (AddMonoidHom.toMultiplicative (zmultiplesHom ℝ (-(2 * π * θ))) n).toAdd = _
  rw [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
    zmultiplesHom_apply, zsmul_eq_mul, mul_comm]

/-- The action of $`\mathbb{Z}` on $`C(S^1, \mathbb{C})` by *rotation through the angle
$`2\pi\theta`*: the integer $`n` sends $`f` to $`z \mapsto f(\exp(2\pi i\theta n) z)`. It is the
pullback of the rotation action of the real line along $`n \mapsto -2\pi\theta n`. -/
def action (θ : ℝ) : CStarAction (Multiplicative ℤ) C(Circle, ℂ) :=
  CStarAction.rotation.comp (angleHom θ)

/-- The integer {lean}`n` acts by $`f \mapsto (z \mapsto f(\exp(2\pi i\theta n) z))`. -/
@[simp]
theorem action_apply_apply (θ : ℝ) (n : Multiplicative ℤ) (f : C(Circle, ℂ)) (z : Circle) :
    action θ n f z = f (𝐞 (n.toAdd * θ) * z) := by
  rw [action, CStarAction.comp_apply, CStarAction.rotation_apply_apply, Real.fourierChar_apply',
    ← Circle.exp_neg]
  congr 3
  rw [toAdd_angleHom]
  ring

/-- The coordinate function $`z \mapsto z` is an eigenvector of the rotation action, with eigenvalue
$`\exp(2\pi i\theta n)` for the integer {lean}`n`. -/
theorem action_coordinate (θ : ℝ) (n : Multiplicative ℤ) :
    action θ n Circle.coordinate = (𝐞 (n.toAdd * θ) : ℂ) • Circle.coordinate := by
  ext z
  simp

end RotationAlgebra

/-- The *rotation C⋆-algebra* $`A_{\theta} = C(S^1, \mathbb{C}) \rtimes \mathbb{Z}`, the full
crossed product of the action of $`\mathbb{Z}` on the circle by rotation through the angle
$`2\pi\theta`, for counting measure on $`\mathbb{Z}`. It is a unital C⋆-algebra, the universal
C⋆-algebra generated by unitaries {forward (full := TauCeti.RotationAlgebra.U₁)}`U₁`,
{forward (full := TauCeti.RotationAlgebra.U₂)}`U₂` with $`U_2 U_1 = \exp(2\pi i\theta) U_1 U_2`. -/
abbrev RotationAlgebra (θ : ℝ) : Type :=
  CStarAction.FullCrossedProduct (RotationAlgebra.action θ) Measure.count

namespace RotationAlgebra

open CStarAction.FullCrossedProduct

variable (θ : ℝ)

/-- The unitary generator {name}`U₁` of the rotation algebra, the coordinate function $`z \mapsto z`
of the coefficient algebra $`C(S^1, \mathbb{C})`. -/
def U₁ : unitary (RotationAlgebra θ) :=
  ⟨coefficient (action θ) Circle.coordinate, Unitary.map_mem _ Circle.coordinate_mem_unitary⟩

/-- The unitary generator {name}`U₂` of the rotation algebra, the canonical unitary of the generator
of $`\mathbb{Z}`. -/
def U₂ : unitary (RotationAlgebra θ) :=
  groupUnitary (action θ) (Multiplicative.ofAdd 1)

theorem coe_U₁ : (U₁ θ : RotationAlgebra θ) = coefficient (action θ) Circle.coordinate :=
  (rfl)

theorem U₂_def : U₂ θ = groupUnitary (action θ) (Multiplicative.ofAdd 1) :=
  (rfl)

/-- The canonical unitaries of the rotation algebra are the powers of {name}`U₂`. -/
theorem U₂_zpow (n : ℤ) : U₂ θ ^ n = groupUnitary (action θ) (Multiplicative.ofAdd n) := by
  rw [U₂_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- *The defining relation of the rotation algebra*: $`U_2 U_1 = \exp(2\pi i\theta) U_1 U_2`. -/
theorem U₂_mul_U₁ :
    (U₂ θ * U₁ θ : RotationAlgebra θ) = (𝐞 θ : ℂ) • (U₁ θ * U₂ θ) := by
  rw [U₂_def, coe_U₁, groupUnitary_mul_coefficient, action_coordinate, map_smul, smul_mul_assoc,
    toAdd_ofAdd, Int.cast_one, one_mul]

/-- The defining relation in conjugation form: $`U_2 U_1 U_2^\star = \exp(2\pi i\theta) U_1`, so
conjugation by {name}`U₂` implements the rotation on the coordinate. -/
theorem U₂_mul_U₁_mul_star_U₂ :
    (U₂ θ : RotationAlgebra θ) * U₁ θ * star (U₂ θ : RotationAlgebra θ) =
      (𝐞 θ : ℂ) • (U₁ θ : RotationAlgebra θ) := by
  rw [U₂_mul_U₁, smul_mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (U₂ θ).property, mul_one]

variable {θ} {B : Type*} [CStarAlgebra B]

/-- *Unital ⋆-homomorphisms out of the rotation algebra are determined by their values on the
generators {name}`U₁` and {name}`U₂`.* -/
@[ext]
theorem starAlgHom_ext {φ ψ : RotationAlgebra θ →⋆ₐ[ℂ] B}
    (h₁ : φ (U₁ θ) = ψ (U₁ θ)) (h₂ : φ (U₂ θ) = ψ (U₂ θ)) : φ = ψ := by
  refine starAlgHom_ext_coefficient_groupUnitary
    (Circle.starAlgHom_ext (map_continuous _) (map_continuous _) h₁) fun g => ?_
  have h : (φ : RotationAlgebra θ →* B).comp ((unitary _).subtype.comp (groupUnitary (action θ))) =
      (ψ : RotationAlgebra θ →* B).comp ((unitary _).subtype.comp (groupUnitary (action θ))) :=
    MonoidHom.ext_mint (by simpa [U₂_def] using h₂)
  exact congr($h g)

/-! # The universal property -/

/-- A pair of unitaries $`V`, $`U` of a unital C⋆-algebra satisfying the defining relation
$`U V = \exp(2\pi i\theta) V U` of the rotation algebra, with $`V` in the role of {name}`U₁` and
$`U` in that of {name}`U₂`. -/
@[ext]
structure UnitaryPair (θ : ℝ) (B : Type*) [CStarAlgebra B] where
  /-- The unitary in the role of {name}`U₁`. -/
  fst : unitary B
  /-- The unitary in the role of {name}`U₂`. -/
  snd : unitary B
  /-- The relation $`U V = \exp(2\pi i\theta) V U`. -/
  snd_mul_fst : (snd : B) * fst = (𝐞 θ : ℂ) • (fst * snd)

/-- The continuous functional calculus of $`V` and the powers of $`U` form a covariant pair for the
rotation action: $`U^n f(V) = f(\exp(2\pi i\theta n) V) U^n`. -/
private theorem covariance (p : UnitaryPair θ B) (g : Multiplicative ℤ) (f : C(Circle, ℂ)) :
    (zpowersHom _ p.snd g : B) * Unitary.circleStarAlgHom p.fst f =
      Unitary.circleStarAlgHom p.fst (action θ g f) * zpowersHom _ p.snd g := by
  rw [zpowersHom_apply]
  -- Conjugation by `Uⁿ` and the rotation agree on the coordinate, hence on `C(S¹, ℂ)`.
  have h : (Unitary.conjStarAlgAut ℂ B (p.snd ^ g.toAdd)).toStarAlgHom.comp
      (Unitary.circleStarAlgHom p.fst) =
      (Unitary.circleStarAlgHom p.fst).comp (action θ g).toStarAlgHom := by
    refine Circle.starAlgHom_ext (map_continuous _) (map_continuous _) ?_
    simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      Unitary.conjStarAlgAut_apply, Unitary.circleStarAlgHom_coordinate, action_coordinate,
      map_smul]
    -- The relation `U V = exp(2πiθ) V U` propagates to `Uⁿ V = exp(2πiθ n) V Uⁿ`.
    have hn := zpow_mul_eq_smul_of_mul_eq_smul_left (u := Unitary.toUnits p.snd) (c := 𝐞 θ)
      p.snd_mul_fst g.toAdd
    rw [← map_zpow, Unitary.val_toUnits_apply, Circle.smul_def, ← AddChar.map_zsmul_eq_zpow,
      zsmul_eq_mul] at hn
    rw [hn, smul_mul_assoc, mul_assoc,
      Unitary.mul_star_self_of_mem (p.snd ^ g.toAdd).property, mul_one]
  have hf := congr($h f * ((p.snd ^ g.toAdd : unitary B) : B))
  simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    Unitary.conjStarAlgAut_apply, mul_assoc,
    Unitary.star_mul_self_of_mem (p.snd ^ g.toAdd).property, mul_one] at hf
  exact hf

/-- The covariant pair integrating to the ⋆-homomorphism out of the rotation algebra determined by
a pair of unitaries satisfying its relation. -/
private def covariantPair (p : UnitaryPair θ B) : CovariantPair (action θ) B where
  coefficient := Unitary.circleStarAlgHom p.fst
  group := zpowersHom _ p.snd
  covariance := covariance p

private theorem covariantPair_coefficient (p : UnitaryPair θ B) :
    (covariantPair p).coefficient = Unitary.circleStarAlgHom p.fst :=
  rfl

private theorem covariantPair_group (p : UnitaryPair θ B) :
    (covariantPair p).group = zpowersHom _ p.snd :=
  rfl

/-- The ⋆-homomorphism integrating the covariant pair of $`(V, U)` sends {name}`U₁` to $`V`. -/
private theorem liftCovariant_covariantPair_U₁ (p : UnitaryPair θ B) :
    liftCovariant (action θ) B (covariantPair p) (U₁ θ) = p.fst := by
  rw [coe_U₁, liftCovariant_coefficient, covariantPair_coefficient,
    Unitary.circleStarAlgHom_coordinate]

/-- The ⋆-homomorphism integrating the covariant pair of $`(V, U)` sends {name}`U₂` to $`U`. -/
private theorem liftCovariant_covariantPair_U₂ (p : UnitaryPair θ B) :
    liftCovariant (action θ) B (covariantPair p) (U₂ θ) = p.snd := by
  rw [U₂_def, liftCovariant_groupUnitary, covariantPair_group, zpowersHom_apply, toAdd_ofAdd,
    zpow_one]

variable (θ B) in
/-- *The universal property of the rotation algebra.* Unital ⋆-homomorphisms from $`A_{\theta}` into
a unital C⋆-algebra {lean}`B`, in any universe, are the pairs $`(V, U)` of unitaries of {lean}`B`
with $`U V = \exp(2\pi i\theta) V U`: such a pair integrates to the unique unital ⋆-homomorphism
sending {name}`U₁` to $`V` and {name}`U₂` to $`U`. This holds for every real {lean}`θ`. -/
def lift : UnitaryPair θ B ≃ (RotationAlgebra θ →⋆ₐ[ℂ] B) where
  toFun p := liftCovariant (action θ) B (covariantPair p)
  invFun φ :=
    { fst := ⟨φ (U₁ θ), Unitary.map_mem φ (U₁ θ).property⟩
      snd := ⟨φ (U₂ θ), Unitary.map_mem φ (U₂ θ).property⟩
      snd_mul_fst := by simp only [← map_mul, U₂_mul_U₁, map_smul] }
  left_inv p := UnitaryPair.ext (Subtype.ext (liftCovariant_covariantPair_U₁ p))
    (Subtype.ext (liftCovariant_covariantPair_U₂ p))
  right_inv φ :=
    starAlgHom_ext (liftCovariant_covariantPair_U₁ _) (liftCovariant_covariantPair_U₂ _)

private theorem lift_apply (p : UnitaryPair θ B) :
    lift θ B p = liftCovariant (action θ) B (covariantPair p) :=
  rfl

/-- The ⋆-homomorphism integrating a pair $`(V, U)` sends the coefficient {lean}`f` to $`f(V)`. -/
@[simp]
theorem lift_coefficient (p : UnitaryPair θ B) (f : C(Circle, ℂ)) :
    lift θ B p (coefficient (action θ) f) = Unitary.circleStarAlgHom p.fst f := by
  rw [lift_apply, liftCovariant_coefficient, covariantPair_coefficient]

/-- The ⋆-homomorphism integrating a pair $`(V, U)` sends the canonical unitary of $`n` to $`U^n`.
-/
@[simp]
theorem lift_groupUnitary (p : UnitaryPair θ B) (g : Multiplicative ℤ) :
    lift θ B p (groupUnitary (action θ) g) = ((p.snd ^ g.toAdd : unitary B) : B) := by
  rw [lift_apply, liftCovariant_groupUnitary, covariantPair_group, zpowersHom_apply]

/-- The ⋆-homomorphism integrating a pair $`(V, U)` sends {name}`U₁` to $`V`. -/
@[simp]
theorem lift_U₁ (p : UnitaryPair θ B) : lift θ B p (U₁ θ) = p.fst :=
  liftCovariant_covariantPair_U₁ p

/-- The ⋆-homomorphism integrating a pair $`(V, U)` sends {name}`U₂` to $`U`. -/
@[simp]
theorem lift_U₂ (p : UnitaryPair θ B) : lift θ B p (U₂ θ) = p.snd :=
  liftCovariant_covariantPair_U₂ p

/-- The pair of unitaries corresponding to a unital ⋆-homomorphism out of $`A_{\theta}` is the pair
of images of {name}`U₁` and {name}`U₂`. -/
@[simp]
theorem coe_lift_symm_apply_fst (φ : RotationAlgebra θ →⋆ₐ[ℂ] B) :
    (((lift θ B).symm φ).fst : B) = φ (U₁ θ) :=
  (rfl)

/-- The pair of unitaries corresponding to a unital ⋆-homomorphism out of $`A_{\theta}` is the pair
of images of {name}`U₁` and {name}`U₂`. -/
@[simp]
theorem coe_lift_symm_apply_snd (φ : RotationAlgebra θ →⋆ₐ[ℂ] B) :
    (((lift θ B).symm φ).snd : B) = φ (U₂ θ) :=
  (rfl)

end RotationAlgebra

end TauCeti
