/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport
public import TauCeti.Algebra.DualNumber.TensorProduct
public import TauCeti.Algebra.DualNumber.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Khovanov Frobenius algebra

Ordinary Khovanov homology assigns to each resolved circle a copy of the rank-two Frobenius algebra
$`R[X]/(X^2)`. Here it is the dual numbers $`R[\varepsilon]`, with $`X = \varepsilon`, together with
the comultiplication and counit

```
Δ 1 = 1 ⊗ ε + ε ⊗ 1,     Δ ε = ε ⊗ ε,
counit 1 = 0,            counit ε = 1.
```

Merging two circles acts by multiplication and splitting one circle acts by $`\Delta`.

This coalgebra structure is a choice, not a canonical structure on every algebra of dual
numbers, so it is installed only as scoped instances, in the namespace that
{syntax command}`open TauCeti.Khovanov` (or {syntax command}`open scoped TauCeti.Khovanov`) opens;
run one of these commands to use it.

## Main definitions and results

* {forward}`TauCeti.Khovanov.coalgebra`: the Khovanov coalgebra structure on $`R[\varepsilon]`.
* {forward}`TauCeti.Khovanov.comul_one`, {forward}`TauCeti.Khovanov.comul_eps`,
  {forward}`DualNumber.khovanov_counit_apply`: the values of the comultiplication and counit.
* {forward}`TauCeti.Khovanov.isCocomm`: the comultiplication is cocommutative.
* {forward}`TauCeti.Khovanov.isFrobenius`: $`R[\varepsilon]` satisfies the Frobenius equation.
  Through Mathlib's {name}`Coalgebra.IsFrobenius.left_eq_comul_comp_mul'` and
  {name}`Coalgebra.IsFrobenius.right_eq_comul_comp_mul'` this identifies $`\Delta \circ m` with both
  mixed composites $`(m \otimes id) \circ (id \otimes \Delta)` and
  $`(id \otimes m) \circ (\Delta \otimes id)`.
* {forward}`TauCeti.Khovanov.frobeniusCoalgebra_sndHom`: reconstructing the Frobenius coalgebra from
  the perfect trace $`\operatorname{sndHom}(R, R)` recovers {forward}`TauCeti.Khovanov.coalgebra`.
* {forward}`TauCeti.Khovanov.mul_compr₂_counit`: the Frobenius form
  $`(a, b) \mapsto \operatorname{counit}(a \cdot b)` is the perfect pairing
  {name}`TauCeti.dualNumberTracePairing`.
* {forward}`TauCeti.Khovanov.counit_basis_mul_basis_rev` and
  {forward}`TauCeti.Khovanov.traceDualBasis_dualNumberBasis_apply`: the basis $`\varepsilon, 1` is
  dual to the basis $`1, \varepsilon` for that pairing;
  {forward}`DualNumber.khovanov_counit_eps_mul_smul_one_add_counit_smul_eps` is the resulting
  expansion
  $`a = \operatorname{counit}(\varepsilon \cdot a) \cdot 1 + \operatorname{counit}(a) \cdot \varepsilon`.
* {forward}`TauCeti.Khovanov.handleElem_eq`, {forward}`TauCeti.Khovanov.counit_handleElem_eq_two`,
  and {forward}`TauCeti.Khovanov.handleElem_sq`: the handle element is $`2 \cdot \varepsilon`, with
  counit $`2` and square $`0`.
* {forward}`TauCeti.Khovanov.baseChangeCoalgEquiv` and
  {forward}`TauCeti.Khovanov.toFrobeniusCoalgEquiv_dualNumberAlgebraTensorAlgEquiv`: for a
  commutative $`R`-algebra $`S`, the algebra isomorphism
  $`S \otimes_{R} R[\varepsilon] \simeq S[\varepsilon]` is an isomorphism of $`S`-coalgebras
  agreeing with the general Frobenius transport {name}`AlgEquiv.toFrobeniusCoalgEquiv`.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000).
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_,
  Algebr. Geom. Topol. 2 (2002).
-/

public section

open TensorProduct DualNumber TrivSqZeroExt

namespace TauCeti.Khovanov

variable (R : Type*) [CommSemiring R]

/-- The Khovanov coalgebra structure on the dual numbers $`R[\varepsilon]`: the comultiplication is
$`\Delta(a + b \varepsilon) = a \cdot (1 \otimes \varepsilon + \varepsilon \otimes 1) + b \cdot (\varepsilon \otimes \varepsilon)`
and the counit is $`a + b \varepsilon \mapsto b`.
-/
noncomputable scoped instance coalgebra : Coalgebra R R[ε] where
  comul := (fstHom R R R).toLinearMap.smulRight (1 ⊗ₜ ε + ε ⊗ₜ 1) +
    (sndHom R R).smulRight (ε ⊗ₜ ε)
  counit := sndHom R R
  coassoc := by
    refine dualNumber_linearMap_ext ?_ ?_ <;> simp [tmul_add, add_tmul]
    abel
  rTensor_counit_comp_comul := by
    refine dualNumber_linearMap_ext ?_ ?_ <;> simp
  lTensor_counit_comp_comul := by
    refine dualNumber_linearMap_ext ?_ ?_ <;> simp

variable {R}

/-- The Khovanov comultiplication of a general dual number. -/
theorem _root_.DualNumber.khovanov_comul_apply (x : R[ε]) :
    Coalgebra.comul (R := R) x = x.fst • (1 ⊗ₜ ε + ε ⊗ₜ 1) + x.snd • (ε ⊗ₜ[R] ε) := by
  simp [Coalgebra.comul]

/-- The Khovanov counit reads off the coefficient of $`\varepsilon`. -/
@[simp]
theorem _root_.DualNumber.khovanov_counit_apply (x : R[ε]) :
    Coalgebra.counit (R := R) x = x.snd := by
  simp [Coalgebra.counit]

variable (R)

/-- Splitting a circle labelled $`1` gives $`1 \otimes \varepsilon + \varepsilon \otimes 1`. -/
@[simp]
theorem comul_one : Coalgebra.comul (R := R) (1 : R[ε]) = 1 ⊗ₜ ε + ε ⊗ₜ 1 := by
  simp [DualNumber.khovanov_comul_apply]

/-- Splitting a circle labelled $`\varepsilon` gives $`\varepsilon \otimes \varepsilon`. -/
@[simp]
theorem comul_eps : Coalgebra.comul (R := R) (ε : R[ε]) = ε ⊗ₜ ε := by
  simp [DualNumber.khovanov_comul_apply]

/-- The Khovanov comultiplication is cocommutative. -/
scoped instance isCocomm : Coalgebra.IsCocomm R R[ε] where
  comm_comp_comul := by
    refine dualNumber_linearMap_ext ?_ ?_ <;> simp [add_comm]

/-- The dual numbers with the Khovanov comultiplication satisfy the Frobenius equation. -/
scoped instance isFrobenius : Coalgebra.IsFrobenius R R[ε] where
  left_eq_right := by
    refine TensorProduct.ext (dualNumber_linearMap_ext ?_ ?_) <;>
      refine dualNumber_linearMap_ext ?_ ?_ <;>
      simp [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, tmul_add, add_tmul]

/-- *Reconstructing the Frobenius coalgebra from the trace {lean}`sndHom R R` recovers the Khovanov
coalgebra.* -/
theorem frobeniusCoalgebra_sndHom :
    (sndHom R R).frobeniusCoalgebra = coalgebra R :=
  (sndHom R R).frobeniusCoalgebra_eq (coalgebra R) rfl (isFrobenius R)

/-- The Frobenius form $`(a, b) \mapsto \operatorname{counit}(a \cdot b)` of the Khovanov coalgebra
is the perfect trace pairing of the dual numbers. -/
theorem mul_compr₂_counit :
    (LinearMap.mul R R[ε]).compr₂ Coalgebra.counit = dualNumberTracePairing R := by
  ext x y
  simp

/-- The basis $`\varepsilon, 1` is dual to the basis $`1, \varepsilon` of $`R[\varepsilon]` for the
Frobenius form. -/
theorem counit_basis_mul_basis_rev (i j : Fin 2) :
    Coalgebra.counit (R := R) (dualNumberBasis R i * dualNumberBasis R j.rev) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The trace-dual basis of $`(1, \varepsilon)` with respect to {lean}`sndHom R R` is
$`(\varepsilon, 1)`. -/
@[simp]
theorem traceDualBasis_dualNumberBasis_apply (i : Fin 2) :
    (sndHom R R).traceDualBasis (dualNumberBasis R) i = dualNumberBasis R i.rev := by
  refine ((LinearMap.mul R R[ε]).compr₂ (sndHom R R)).toPerfPair.injective
    ((dualNumberBasis R).ext fun j => ?_)
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply,
    LinearMap.mul_apply_apply, LinearMap.traceDualBasis_mul, Module.Basis.repr_self_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The handle element $`m (\Delta 1)` of the Khovanov Frobenius algebra is $`2 \cdot \varepsilon`.
-/
@[simp]
theorem handleElem_eq : Coalgebra.handleElem R R[ε] = (2 : R) • (ε : R[ε]) := by
  simp [Coalgebra.handleElem_def, comul_one, two_smul]

/-- Evaluating the Khovanov counit on the handle element gives $`2`. -/
theorem counit_handleElem_eq_two :
    Coalgebra.counit (R := R) (Coalgebra.handleElem R R[ε]) = 2 := by
  simp

/-- In the Khovanov Frobenius algebra, the square of the handle element vanishes. -/
theorem handleElem_sq : Coalgebra.handleElem R R[ε] ^ 2 = 0 := by
  ext <;> simp [handleElem_eq, sq]

variable {R}

/-- Expansion of a dual number in the basis $`1, \varepsilon` with coefficients computed by the
Frobenius form against the dual basis $`\varepsilon, 1`. -/
theorem _root_.DualNumber.khovanov_counit_eps_mul_smul_one_add_counit_smul_eps (a : R[ε]) :
    Coalgebra.counit (R := R) (ε * a) • (1 : R[ε]) + Coalgebra.counit (R := R) a • ε = a := by
  ext <;> simp

section BaseChange

variable (R) (S : Type*) [CommSemiring S] [Algebra R S]

/-- Base change of the Khovanov coalgebra: $`S \otimes_{R} R[\varepsilon] \simeq S[\varepsilon]` as
{lean}`S`-coalgebras, where $`S \otimes_{R} R[\varepsilon]` carries the base change of the Khovanov
coalgebra over {lean}`R`. Its underlying map is the algebra isomorphism
{name}`TauCeti.dualNumberAlgebraTensorAlgEquiv`. -/
noncomputable def baseChangeCoalgEquiv : S ⊗[R] R[ε] ≃ₗc[S] S[ε] :=
  { (dualNumberAlgebraTensorAlgEquiv R S S).toLinearEquiv with
    counit_comp := by
      refine ((dualNumberBasis R).baseChange S).ext fun i => ?_
      fin_cases i <;> simp
    map_comp_comul := by
      refine ((dualNumberBasis R).baseChange S).ext fun i => ?_
      fin_cases i <;> simp [tmul_add] }

/-- The underlying map of {name}`baseChangeCoalgEquiv` is the algebra isomorphism
{name}`TauCeti.dualNumberAlgebraTensorAlgEquiv`. -/
@[simp]
theorem coe_baseChangeCoalgEquiv :
    ⇑(baseChangeCoalgEquiv R S) = dualNumberAlgebraTensorAlgEquiv R S S := (rfl)

/-- {name}`baseChangeCoalgEquiv` coincides with the general Frobenius transport
{name}`AlgEquiv.toFrobeniusCoalgEquiv` applied to {name}`dualNumberAlgebraTensorAlgEquiv`. -/
theorem toFrobeniusCoalgEquiv_dualNumberAlgebraTensorAlgEquiv :
    AlgEquiv.toFrobeniusCoalgEquiv (R := S) (A := S ⊗[R] R[ε]) (B := S[ε])
        (dualNumberAlgebraTensorAlgEquiv R S S)
        (fun x => by simpa using CoalgHomClass.counit_comp_apply (baseChangeCoalgEquiv R S) x) =
      baseChangeCoalgEquiv R S :=
  CoalgEquiv.ext fun _ => by simp

end BaseChange

end TauCeti.Khovanov
