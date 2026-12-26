/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Prod
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the Spin homomorphism on orthogonal sums

For quadratic forms $`Q_1` and $`Q_2` over a topological commutative ring $`R`, the orthogonal-sum
Spin homomorphism (the {name}`CliffordAlgebra.spinGroupProd` of $`Q_1` and $`Q_2`) multiplies the
Spin maps induced by the two canonical quadratic inclusions, the
{name}`QuadraticMap.Isometry.inl` and the {name}`QuadraticMap.Isometry.inr` of $`Q_1` and $`Q_2`.
Each inclusion map is continuous for the canonical
Clifford-algebra subtype topologies ({name}`QuadraticMap.Isometry.continuous_spinGroupMap`), so
$`\operatorname{spinGroupProd}(Q_1, Q_2)` is continuous whenever multiplication on the Clifford
algebra ({name}`CliffordAlgebra`) of the product form ({name}`QuadraticMap.prod`) of $`Q_1` and
$`Q_2` is continuous.

## Main definitions

* {forward}`TauCeti.spinGroupProdContinuousMonoidHom`: $`\operatorname{spinGroupProd}(Q_1, Q_2)`
  bundled as a continuous monoid homomorphism from the product of the groups {name}`spinGroup` of
  $`Q_1` and of $`Q_2` to the {name}`spinGroup` of the product form ({name}`QuadraticMap.prod`) of
  $`Q_1` and $`Q_2`.

## Main results

* {forward}`TauCeti.continuous_spinGroupProd`: continuity of
  $`\operatorname{spinGroupProd}(Q_1, Q_2)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2.
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra

variable {R M₁ M₂ : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)
  [ContinuousMul (CliffordAlgebra (Q₁.prod Q₂))]

/-- *The orthogonal-sum Spin homomorphism {name}`spinGroupProd` is continuous* for the canonical
Clifford-algebra subtype topologies whenever multiplication on {lean}`CliffordAlgebra (Q₁.prod Q₂)`
is continuous. -/
@[fun_prop]
theorem continuous_spinGroupProd : Continuous (spinGroupProd Q₁ Q₂) :=
  (((QuadraticMap.Isometry.inl Q₁ Q₂).continuous_spinGroupMap.comp continuous_fst).mul
    ((QuadraticMap.Isometry.inr Q₁ Q₂).continuous_spinGroupMap.comp continuous_snd)).congr
      fun x ↦ (spinGroupProd_apply Q₁ Q₂ x).symm

/-- *The orthogonal-sum Spin homomorphism {name}`spinGroupProd`, bundled as a continuous
homomorphism* {lean}`spinGroup Q₁ × spinGroup Q₂ →ₜ* spinGroup (Q₁.prod Q₂)`. -/
def spinGroupProdContinuousMonoidHom :
    spinGroup Q₁ × spinGroup Q₂ →ₜ* spinGroup (Q₁.prod Q₂) :=
  ⟨spinGroupProd Q₁ Q₂, continuous_spinGroupProd Q₁ Q₂⟩

/-- The underlying monoid homomorphism of {name}`spinGroupProdContinuousMonoidHom` is
{name}`spinGroupProd`. -/
@[simp]
theorem coeMonoidHom_spinGroupProdContinuousMonoidHom :
    (spinGroupProdContinuousMonoidHom Q₁ Q₂ :
        spinGroup Q₁ × spinGroup Q₂ →* spinGroup (Q₁.prod Q₂)) =
      spinGroupProd Q₁ Q₂ :=
  (rfl)

/-- Evaluating {name}`spinGroupProdContinuousMonoidHom` applies {name}`spinGroupProd`. -/
@[simp]
theorem spinGroupProdContinuousMonoidHom_apply (x : spinGroup Q₁ × spinGroup Q₂) :
    spinGroupProdContinuousMonoidHom Q₁ Q₂ x = spinGroupProd Q₁ Q₂ x :=
  (rfl)

end TauCeti

end
