/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Gradient
import scripts.DocRoles

set_option doc.verso true

/-!
# Directional and Fréchet derivatives of symmetric-algebra polynomial evaluations

Let $`\mathbb{k}` be a nontrivially normed field and $`M` a $`\mathbb{k}`-vector space. Every
symmetric tensor $`p \in \operatorname{SymmetricAlgebra}(\mathbb{k}, M)` defines a polynomial
function $`\xi \mapsto \operatorname{lift}(\xi)(p)` (using {name}`SymmetricAlgebra.lift`) on the
algebraic dual $`\operatorname{Dual}(\mathbb{k}, M)` (see {name}`Module.Dual`) and,
when $`E` is a normed $`\mathbb{k}`-vector space, a function
$`\eta \mapsto \operatorname{lift}(\eta)(p)` (with $`\eta` viewed as a linear map, using
{name}`SymmetricAlgebra.lift`) on the continuous dual $`\operatorname{StrongDual}(\mathbb{k}, E)`.

This module establishes the ordinary calculus formulas identifying the directional derivative along
an affine line $`t \mapsto \xi + t \cdot \eta` and the Fréchet derivative on
$`\operatorname{StrongDual}(\mathbb{k}, E)` with the algebraic gradient
$`\operatorname{gradient}(\xi, p)`, without depending on manifold infrastructure.

## Main results

* {forward}`SymmetricAlgebra.hasDerivAt_lift_add_smul`,
  {forward}`SymmetricAlgebra.hasDerivAt_lift_add_smul_zero`,
  {forward}`SymmetricAlgebra.deriv_lift_add_smul`,
  {forward}`SymmetricAlgebra.deriv_lift_add_smul_zero`: directional derivative of
  $`t \mapsto \operatorname{lift}(\xi + t \cdot \eta)(p)` (using {name}`SymmetricAlgebra.lift`)
  along an affine line in $`\operatorname{Dual}(\mathbb{k}, M)` ({name}`Module.Dual`).
* {forward}`SymmetricAlgebra.hasFDerivAt_lift`: Fréchet derivative at
  $`\xi \in \operatorname{StrongDual}(\mathbb{k}, E)` of
  $`\eta \mapsto \operatorname{lift}(\eta)(p)` (with $`\eta` viewed as a linear map, using
  {name}`SymmetricAlgebra.lift`), identified via {name}`ContinuousLinearMap.apply` with
  $`\operatorname{gradient}(\xi, p)` ({name}`SymmetricAlgebra.gradient`, with $`\xi` viewed as a
  linear map).

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer
  (1999), §10.1 (functional derivatives of polynomial functions on the dual of a Lie algebra).
-/

public section

namespace SymmetricAlgebra

section AffineLineDeriv

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [AddCommMonoid M] [Module 𝕜 M]

/-- *Directional derivative along an affine line of linear forms.* The derivative at {lean}`t₀` of
$`t \mapsto \operatorname{lift}(\xi + t \cdot \eta)(p)` (using {name}`SymmetricAlgebra.lift`) is
{lean}`η` paired with {lean}`gradient (ξ + t₀ • η) p`.
-/
theorem hasDerivAt_lift_add_smul (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) (t₀ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ lift (ξ + t • η) p)
      (η (gradient (ξ + t₀ • η) p)) t₀ := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [gradient_algebraMap, map_zero]
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
      hasDerivAt_const t₀ r
  | ι x =>
    rw [gradient_ι]
    simpa only [lift_ι_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, one_mul, id_eq] using ((hasDerivAt_id t₀).mul_const (η x)).const_add (ξ x)
  | add p q hp hq =>
    rw [map_add, map_add]
    simpa only [map_add] using hp.fun_add hq
  | mul p q hp hq =>
    have hmul := hp.fun_mul hq
    simp only [← map_mul] at hmul
    convert hmul using 1
    rw [gradient_mul, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
      smul_eq_mul]
    ring

/-- At $`t = 0`, the directional derivative of
$`t \mapsto \operatorname{lift}(\xi + t \cdot \eta)(p)` (using {name}`SymmetricAlgebra.lift`) is
{lean}`η (gradient ξ p)`. -/
theorem hasDerivAt_lift_add_smul_zero (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) :
    HasDerivAt (fun t : 𝕜 ↦ lift (ξ + t • η) p)
      (η (gradient ξ p)) 0 := by
  simpa using hasDerivAt_lift_add_smul p ξ η 0

/-- The derivative at {lean}`t₀` of $`t \mapsto \operatorname{lift}(\xi + t \cdot \eta)(p)` (using
{name}`SymmetricAlgebra.lift`) is {lean}`η (gradient (ξ + t₀ • η) p)`. -/
theorem deriv_lift_add_smul (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) (t₀ : 𝕜) :
    deriv (fun t : 𝕜 ↦ lift (ξ + t • η) p) t₀ =
      η (gradient (ξ + t₀ • η) p) :=
  (hasDerivAt_lift_add_smul p ξ η t₀).deriv

/-- The derivative at $`0` of $`t \mapsto \operatorname{lift}(\xi + t \cdot \eta)(p)` (using
{name}`SymmetricAlgebra.lift`) is {lean}`η (gradient ξ p)`. -/
theorem deriv_lift_add_smul_zero (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) :
    deriv (fun t : 𝕜 ↦ lift (ξ + t • η) p) 0 =
      η (gradient ξ p) :=
  (hasDerivAt_lift_add_smul_zero p ξ η).deriv

end AffineLineDeriv

section FDeriv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- *Fréchet derivative of polynomial evaluation on {lean}`StrongDual 𝕜 E`.* Under the biduality map
{lean}`ContinuousLinearMap.apply (E' := E) 𝕜 𝕜`, the Fréchet derivative at {lean}`ξ` of
$`\eta \mapsto \operatorname{lift}(\eta)(p)` (with $`\eta` viewed as a linear map, using
{name}`SymmetricAlgebra.lift`) is {lean}`gradient ξ.toLinearMap p`. -/
theorem hasFDerivAt_lift (p : SymmetricAlgebra 𝕜 E)
    (ξ : StrongDual 𝕜 E) :
    HasFDerivAt (fun η : StrongDual 𝕜 E ↦ lift η.toLinearMap p)
      (ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p)) ξ := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [gradient_algebraMap, map_zero]
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
      hasFDerivAt_const r ξ
  | ι x =>
    rw [gradient_ι]
    simp_rw [lift_ι_apply, ContinuousLinearMap.coe_coe]
    exact (ContinuousLinearMap.apply 𝕜 𝕜 x : StrongDual 𝕜 E →L[𝕜] 𝕜).hasFDerivAt
  | add p q hp hq =>
    rw [map_add, map_add]
    simpa only [map_add] using hp.fun_add hq
  | mul p q hp hq =>
    rw [gradient_mul, map_add, map_smul, map_smul]
    simpa only [map_mul] using hp.fun_mul hq

end FDeriv

end SymmetricAlgebra
