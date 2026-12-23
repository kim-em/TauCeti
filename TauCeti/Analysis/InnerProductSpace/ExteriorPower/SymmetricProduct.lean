/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.SymmetricProduct.Basic
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric properties of the symmetric exterior product on the exterior square

On real inner product spaces with a finite-dimensional codomain $`F` (and arbitrary real inner
product space domain $`E`), the inner product of $`\operatorname{symmMap}_2(f, g)(a \land b)` with
$`u \land w` is given by the mixed-space coefficient formula
$`\frac{\langle f(a), u\rangle \langle g(b), w\rangle + \langle g(a), u\rangle \langle f(b), w\rangle - \langle f(a), w\rangle \langle g(b), u\rangle - \langle g(a), w\rangle \langle f(b), u\rangle}{2}`,
which has the same sign convention as
{name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic")}`TauCeti.FourTensor.kulkarniNomizu`
(i.e.
{name (scope := "TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu")}`LinearMap.BilinForm.kulkarniNomizu`
with the final two slots swapped); when $`E = F`, it equals $`\frac{1}{2}` times
{name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic")}`TauCeti.FourTensor.kulkarniNomizu`
of $`h` and $`k` evaluated at $`(a, b, u, w)` for the bilinear forms
$`h(x, y) = \langle f(x), y\rangle` and $`k(x, y) = \langle g(x), y\rangle`. When both $`E` and $`F`
are finite-dimensional, it follows that
$`(\operatorname{symmMap}_2(f, g))^* = \operatorname{symmMap}_2(f^*, g^*)`, so symmetric
endomorphisms $`f, g` have a symmetric exterior product $`\operatorname{symmMap}_2(f, g)`.

## Main results

* {forward}`exteriorPower.inner_symmMap₂_ιMulti_two`: inner product of
  $`\operatorname{symmMap}_2(f, g)(a \land b)` against $`u \land w`.
* {forward}`exteriorPower.adjoint_symmMap₂`:
  $`(\operatorname{symmMap}_2(f, g))^* = \operatorname{symmMap}_2(f^*, g^*)`.
* {forward}`LinearMap.IsSymmetric.symmMap₂`: symmetry of $`\operatorname{symmMap}_2(f, g)` for
  symmetric $`f` and $`g`.

## References

* C. Böhm and B. Wilking, _Manifolds with positive curvature operators are space forms_, Ann. of
  Math. (2) 167 (2008), 1079–1097, §1–2.
-/

public section

namespace exteriorPower

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- For a finite-dimensional codomain {lean}`F` (and arbitrary real inner product space {lean}`E`),
the inner product of $`\operatorname{symmMap}_2(f, g)(a \land b)` with $`u \land w` satisfies the
mixed-space coefficient formula
{lean}`(⟪f a, u⟫ * ⟪g b, w⟫ + ⟪g a, u⟫ * ⟪f b, w⟫ - ⟪f a, w⟫ * ⟪g b, u⟫ - ⟪g a, w⟫ * ⟪f b, u⟫) / 2`,
sharing the sign convention of
{name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic")}`TauCeti.FourTensor.kulkarniNomizu`
({name (scope := "TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu")}`LinearMap.BilinForm.kulkarniNomizu`
with the final two slots swapped) and specializing to $`\frac{1}{2}` times
{name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic")}`TauCeti.FourTensor.kulkarniNomizu`
of $`h` and $`k` evaluated at $`(a, b, u, w)` when $`E = F` with $`h(x, y) = \langle f(x), y\rangle`
and $`k(x, y) = \langle g(x), y\rangle`. -/
theorem inner_symmMap₂_ιMulti_two (f g : E →ₗ[ℝ] F) (a b : E) (u w : F) :
    ⟪symmMap₂ f g (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![u, w]⟫ =
      (⟪f a, u⟫ * ⟪g b, w⟫ + ⟪g a, u⟫ * ⟪f b, w⟫ -
        ⟪f a, w⟫ * ⟪g b, u⟫ - ⟪g a, w⟫ * ⟪f b, u⟫) / 2 := by
  rw [symmMap₂_apply_ιMulti, real_inner_smul_left, inner_add_left,
    inner_ιMulti_two, inner_ιMulti_two, invOf_eq_inv]
  ring

/-- The adjoint of {lean}`symmMap₂ f g` on {lean}`⋀[ℝ]^2` is {lean}`symmMap₂ f.adjoint g.adjoint`.
-/
@[simp]
theorem adjoint_symmMap₂ (f g : E →ₗ[ℝ] F) :
    (symmMap₂ f g).adjoint = symmMap₂ f.adjoint g.adjoint :=
  linearMap_ext_inner_ιMulti_two fun a b u w ↦ by
    rw [LinearMap.adjoint_inner_left, real_inner_comm _ (ιMulti ℝ 2 ![a, b]),
      inner_symmMap₂_ιMulti_two, inner_symmMap₂_ιMulti_two]
    simp only [LinearMap.adjoint_inner_left, real_inner_comm]
    ring

/-- The symmetric exterior product of two symmetric endomorphisms of {lean}`E` is a symmetric
endomorphism of {lean}`⋀[ℝ]^2 E`. -/
theorem _root_.LinearMap.IsSymmetric.symmMap₂ {f g : Module.End ℝ E}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    (exteriorPower.symmMap₂ f g).IsSymmetric := fun x y ↦ by
  rw [← LinearMap.adjoint_inner_right, adjoint_symmMap₂, hf.adjoint_eq, hg.adjoint_eq]

end exteriorPower
