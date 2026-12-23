/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Basic
public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

set_option doc.verso true

/-!
# Translation actions on algebras of continuous functions

A continuous action of a topological group $`G` on a compact space $`X` induces a point-norm
continuous action {forward}`TauCeti.CStarAction.ofMulAction` of $`G` on the commutative
C⋆-algebra $`C(X, \mathbb{C})` by translation, $`(g \cdot f)(x) = f(g^{-1} \cdot x)`. Each
automorphism is composition with the homeomorphism $`x \mapsto g^{-1} \cdot x`, and continuity of
the orbit of $`f` is continuity of the curried map $`(g, x) \mapsto f(g^{-1} \cdot x)`, since the
norm topology on $`C(X, \mathbb{C})` is the compact-open topology.

The _rotation action_ {forward}`TauCeti.CStarAction.rotation` of the real line on
$`C(S^1, \mathbb{C})` is the translation action of the circle group pulled back along
$`t \mapsto \exp(i t)`, {name}`Circle.expContinuousMonoidHom`, so that
$`\operatorname{rotation}(t)(f)(z) = f(\exp(-i t) z)`. It is the basic example of a C⋆-dynamical
system on a commutative algebra. The coordinate function {name}`Circle.coordinate`, $`u(z) = z`,
a unitary of $`C(S^1, \mathbb{C})` by {name}`Circle.coordinate_mem_unitary`, is an eigenvector of
the rotation action, $`\alpha_t(u) = \exp(-i t) u`,
{forward}`TauCeti.CStarAction.rotation_coordinate`.

## References

Dana Williams, _Crossed Products of C⋆-Algebras_, Chapter 2, for translation actions on
$`C_0(X)`.
-/

public section

noncomputable section

namespace TauCeti.CStarAction

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The translation action $`(g \cdot f)(x) = f (g^{-1} \cdot x)` on $`C(X, \mathbb{C})` induced by
a continuous action of a topological group on a compact space. -/
def ofMulAction : CStarAction G C(X, ℂ) where
  toMonoidHom :=
    { toFun g := (Homeomorph.smul g⁻¹).compStarAlgEquiv' ℂ ℂ
      map_one' := by
        ext
        simp
      map_mul' g h := by
        ext
        simp [mul_smul] }
  continuous_orbit f :=
    (ContinuousMap.curry (f.comp ⟨fun p : G × X => p.1⁻¹ • p.2, by fun_prop⟩)).continuous

variable {G X}

@[simp]
theorem ofMulAction_apply_apply (g : G) (f : C(X, ℂ)) (x : X) :
    ofMulAction G X g f x = f (g⁻¹ • x) :=
  (rfl)

end TauCeti.CStarAction

namespace TauCeti.CStarAction

open Complex

/-- The rotation action of the real line on $`C(S^1, \mathbb{C})`: the real number $`t` acts by
$`f \mapsto (z \mapsto f(\exp(i t)^{-1} z))`. -/
def rotation : CStarAction (Multiplicative ℝ) C(Circle, ℂ) :=
  (ofMulAction Circle Circle).comp Circle.expContinuousMonoidHom

@[simp]
theorem rotation_apply_apply (t : Multiplicative ℝ) (f : C(Circle, ℂ)) (z : Circle) :
    rotation t f z = f ((Circle.exp t.toAdd)⁻¹ * z) := by
  simp [rotation]

/-- The coordinate function is an eigenvector of the rotation action. -/
theorem rotation_coordinate (t : ℝ) :
    rotation (Multiplicative.ofAdd t) Circle.coordinate = exp (-I * t) • Circle.coordinate := by
  ext z
  simp [Circle.coe_exp, ← Complex.exp_neg, mul_comm]

end TauCeti.CStarAction
