/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit norms in an unramified quadratic basis

Let $`L/K` be an unramified quadratic extension of nonarchimedean local fields, and let
$`(1, \omega)` be a basis of $`\mathcal{O}[L]` over $`\mathcal{O}[K]`, with
$`T = \operatorname{Tr}(\omega)` and $`N = N(\omega)`. The norm of $`x + y \omega` is the binary
form $`x^2 + T x y + N y^2`. Modulo $`\mathcal{m}[K]` this is the norm form of the residue extension
$`\mathcal{k}[L]/\mathcal{k}[K]` in the basis given by $`1` and the residue of $`\omega`, which is
anisotropic. So the value $`x^2 + T x y + N y^2` is a unit exactly when the pair $`(x, y)` is
primitive, that is when $`x` or $`y` is a unit.

This is the unramified counterpart of
{name (scope := "TauCeti.NumberTheory.LocalField.Norm.Eisenstein")}`TauCeti.isUnit_norm_iff_eisensteinQuadraticBasis_repr_zero`,
where only the first coordinate decides. It applies to the bases $`(1, (\sqrt{a} - b)/s)` of
{name}`TauCeti.exists_basis_integerRing_of_sq_eq_of_isUnit_discrim`. These include the basis
$`(1, (\sqrt{u} - b)/\pi^e)` for the nonsquare unit $`u` of maximal quadratic defect, and the basis
$`(1, \sqrt{a})` for a nonsquare unit $`a` in odd residue characteristic.

## Main results

* {forward}`Module.Basis.isUnit_sq_add_mul_mul_trace_add_sq_mul_norm_iff`: in a basis $`(1, \omega)`
  of $`\mathcal{O}[L]` over $`\mathcal{O}[K]` for an unramified quadratic $`L/K`, the value
  $`x^2 + x y T + y^2 N` is a unit exactly when $`x` or $`y` is a unit.
* {forward}`TauCeti.isUnit_sq_add_mul_mul_trace_add_sq_mul_norm_iff_of_isUnit_discrim`: the same for
  an integer $`\omega` of $`L` whose discriminant $`\operatorname{Tr}(\omega)^2 - 4 N(\omega)` is a
  unit.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
* J.-P. Serre, _Local Fields_, Chapter III, §5.
-/

public section

open ValuativeRel

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

namespace Module.Basis

/-- *Primitive pairs have unit norm in an unramified quadratic extension* (O'Meara §63A). Let $`L/K`
be unramified and let $`(1, \omega)` be a basis of $`\mathcal{O}[L]` over $`\mathcal{O}[K]`, with
$`T = \operatorname{Tr}(\omega)` and $`N = N(\omega)`. For $`x y : \mathcal{O}[K]`, the norm
$`x^2 + x y T + y^2 N` of $`x + y \omega` is a unit exactly when {lean}`x` or {lean}`y` is a unit.
-/
theorem isUnit_sq_add_mul_mul_trace_add_sq_mul_norm_iff [TauCeti.IsUnramified K L]
    (B : Module.Basis (Fin 2) 𝒪[K] 𝒪[L]) (hB : B 0 = 1) (x y : 𝒪[K]) :
    IsUnit (x ^ 2 + x * y * Algebra.trace 𝒪[K] 𝒪[L] (B 1) +
        y ^ 2 * Algebra.norm 𝒪[K] (B 1)) ↔ IsUnit x ∨ IsUnit y := by
  have h := B.norm_eq_of_apply_zero_eq_one hB (B.equivFun.symm ![x, y])
  simp only [← B.equivFun_apply, LinearEquiv.apply_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [← h, TauCeti.isUnit_norm_integerRing_iff,
    TauCeti.IsUnramified.isUnit_iff_exists_isUnit_repr B, Fin.exists_fin_two]
  simp

end Module.Basis

namespace TauCeti

variable [Algebra.IsQuadraticExtension K L]

/-- *Primitive pairs have unit norm at a unit discriminant* (O'Meara §63A). If
$`\omega \in \mathcal{O}[L]` has discriminant $`\operatorname{Tr}(\omega)^2 - 4 N(\omega)` a unit of
$`\mathcal{O}[K]`, then for $`x y : \mathcal{O}[K]` the norm
$`x^2 + x y \operatorname{Tr}(\omega) + y^2 N(\omega)` of $`x + y \omega` is a unit exactly when
{lean}`x` or {lean}`y` is a unit. -/
theorem isUnit_sq_add_mul_mul_trace_add_sq_mul_norm_iff_of_isUnit_discrim {ω : 𝒪[L]}
    (hω : IsUnit (Algebra.trace 𝒪[K] 𝒪[L] ω ^ 2 - 4 * Algebra.norm 𝒪[K] ω)) (x y : 𝒪[K]) :
    IsUnit (x ^ 2 + x * y * Algebra.trace 𝒪[K] 𝒪[L] ω + y ^ 2 * Algebra.norm 𝒪[K] ω) ↔
      IsUnit x ∨ IsUnit y := by
  have := isUnramified_of_isUnit_discrim hω
  simpa using (unramifiedQuadraticBasis hω).isUnit_sq_add_mul_mul_trace_add_sq_mul_norm_iff
    (unramifiedQuadraticBasis_zero hω) x y

end TauCeti
