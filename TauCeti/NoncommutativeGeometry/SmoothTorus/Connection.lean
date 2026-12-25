/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SmoothTorus.Derivation
public import TauCeti.RingTheory.Connection.Right.CurvatureTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# Curvature of connections on projective modules over the smooth noncommutative torus

A connection on a finite projective right module over $`\mathcal{A}_{\theta}` is a pair of covariant
derivatives $`\nabla_1, \nabla_2` along the basic derivations $`\delta_1, \delta_2`, and its
curvature is the module endomorphism $`[\nabla_1, \nabla_2]`. For the module cut out of the free
module $`\mathcal{A}_{\theta}^n` by an idempotent matrix $`e`, the normalized curvature trace
$`(2\pi i)^{-1} \tau(\operatorname{Tr} [\nabla_1, \nabla_2])` does not depend on the connection, and
it is the value $`(\varphi \# \operatorname{Tr})(e, e, e)` of the matrix extension of the
fundamental cyclic two-cocycle
$`\varphi(a_0, a_1, a_2) = (2\pi i)^{-1} \tau(a_0 (\delta_1 a_1 \, \delta_2 a_2 - \delta_2 a_1 \, \delta_1 a_2))`.
This is Connes' description of the pairing of $`\varphi` with the class of $`e` as the first Chern
number of the module, computed from the curvature of any connection, for instance the Grassmann
connection $`e \circ \delta_j`.

## Main results

* {forward}`TauCeti.SmoothNoncommutativeTorus.matrixCochainExtension_fundamentalCocycle_eq_rangeEndTrace`:
  $`(\varphi \# \operatorname{Tr})(e, e, e) = (2\pi i)^{-1} \tau(\operatorname{Tr} [\nabla_1, \nabla_2])`
  for every idempotent matrix $`e` over $`\mathcal{A}_{\theta}` and all connections along
  $`\delta_1` and $`\delta_2` on the range of $`e`.

## References

* A. Connes, *C\*-algèbres et géométrie différentielle*, C. R. Acad. Sci. Paris Sér. A-B 290
  (1980), A599–A604.
* A. Connes, _Noncommutative Geometry_, Academic Press, 1994, Chapter III, §3, and Chapter IV,
  §6.
-/

public section

namespace TauCeti.SmoothNoncommutativeTorus

open RightConnection Complex Real

variable {θ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The curvature-trace formula on the smooth noncommutative torus.* For an idempotent matrix
{lean}`e` over $`\mathcal{A}_{\theta}` and connections $`\nabla_1, \nabla_2` along the basic
derivations $`\delta_1, \delta_2` on the range of {lean}`e` acting on
$`\mathcal{A}_{\theta}^{\iota}`, the matrix extension of the fundamental cocycle at $`(e, e, e)` is
the normalized curvature trace $`(2\pi i)^{-1} \tau(\operatorname{Tr} [\nabla_1, \nabla_2])`. -/
theorem matrixCochainExtension_fundamentalCocycle_eq_rangeEndTrace
    {e : Matrix ι ι (SmoothNoncommutativeTorus θ)} (he : IsIdempotentElem e)
    (c₁ : RightConnection (E := LinearMap.range
      (Matrix.mulVecBilin (SmoothNoncommutativeTorus θ) (SmoothNoncommutativeTorus θ)ᵐᵒᵖ e))
      (derivation₁ θ))
    (c₂ : RightConnection (E := LinearMap.range
      (Matrix.mulVecBilin (SmoothNoncommutativeTorus θ) (SmoothNoncommutativeTorus θ)ᵐᵒᵖ e))
      (derivation₂ θ)) :
    matrixCochainExtension ι 2
        ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
          MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![e, e, e] =
      (2 * π * I)⁻¹ * rangeEndTrace (trace θ)
        (Matrix.mulVecBilin (SmoothNoncommutativeTorus θ) (SmoothNoncommutativeTorus θ)ᵐᵒᵖ e)
        (curvature c₁ c₂ commute_derivation₁_derivation₂) := by
  rw [coe_fundamentalCocycle, map_smul, smul_apply, smul_eq_mul,
    rangeEndTrace_curvature_eq_matrixCochainExtension trace_mul_comm trace_derivation₁
      trace_derivation₂ commute_derivation₁_derivation₂ he c₁ c₂]

end TauCeti.SmoothNoncommutativeTorus
