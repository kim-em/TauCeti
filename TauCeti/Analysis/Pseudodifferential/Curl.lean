/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CurlSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The curl in dimension three as a classical symbol

The principal symbol of the curl $`\operatorname{curl} = \star d` on $`1`-forms of an oriented
three-dimensional space is $`\sigma(\operatorname{curl})(x, \xi) = i \star (\xi \wedge \cdot)`, the
symbol $`i \xi \times \cdot` ({name}`TauCeti.HomogeneousSymbol.curl`). This file adds two facts
about it.

* {forward}`TauCeti.HomogeneousSymbol.adjoint_curl_comp_curl`:
  $`\sigma(\operatorname{curl})^\dagger \sigma(\operatorname{curl}) = \sigma(d)^\dagger \sigma(d)`
  on $`1`-forms, since the Hodge star $`\textstyle\bigwedge^2 E \to \bigwedge^1 E` is an isometry.
* On the coordinate space $`\mathbb{R}^n` with $`n = 3`, the curl is the first-order differential
  operator $`\operatorname{curl} u = \sum_j \star (e_j \wedge \partial_j u)` on
  $`(\textstyle\bigwedge^1 \mathbb{R}^n)_{\mathbb{C}}`-valued functions. It is a classical symbol of
  order $`1` ({forward}`TauCeti.ClassicalSymbol.curl`) whose quantization is this differential
  operator on Schwartz input ({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_curl`), with
  no smoothing remainder, and whose principal symbol is {name}`TauCeti.HomogeneousSymbol.curl`
  ({forward}`TauCeti.ClassicalSymbol.principal_curl`); in particular it is not elliptic
  ({forward}`TauCeti.ClassicalSymbol.not_isElliptic_curl`). It is an instance of the classical
  symbol {name}`TauCeti.ClassicalSymbol.ofLinear` $`L` of a first-order operator
  $`u \mapsto -i \sum_j L(e_j) \partial_j u` with constant coefficients, whose full and principal
  symbol is $`L \xi`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (symbol sequences of complexes of differential operators).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1 (the Hodge star).
-/

public section

noncomputable section

open Module
open scoped ContDiff RealInnerProductSpace LineDeriv SchwartzMap

namespace TauCeti

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 3)]
  (o : Orientation ℝ E (Fin 3))

/-- *$`\operatorname{curl}^* \operatorname{curl} = d^* d` on $`1`-forms*: since the Hodge star is an
isometry, the symbol of the curl has the same square as the symbol of the exterior derivative on
$`1`-forms. -/
theorem adjoint_curl_comp_curl :
    (curl X E o).adjoint.comp (curl X E o) = (extDeriv X E 1).adjoint.comp (extDeriv X E 1) := by
  have h : 1 + 1 + 1 = finrank ℝ E := (Fact.out : finrank ℝ E = 3).symm
  -- The complexified star `S` satisfies `S† S = 1`.
  have hS : ContinuousLinearMap.adjoint
      (LinearMap.toContinuousLinearMap (o.hodgeStar h).toLinearMap).complexifyL2 ∘L
        (LinearMap.toContinuousLinearMap (o.hodgeStar h).toLinearMap).complexifyL2 =
      ContinuousLinearMap.id ℂ _ := by
    rw [ContinuousLinearMap.adjoint_complexifyL2, ← ContinuousLinearMap.complexifyL2_comp,
      o.adjoint_hodgeStar_comp_hodgeStar h, ContinuousLinearMap.one_def,
      ContinuousLinearMap.complexifyL2_id]
  ext1
  funext p
  simp only [coefficient_comp, coefficient_adjoint, coefficient_curl_eq_comp_extDeriv,
    ContinuousLinearMap.adjoint_comp]
  rw [ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc _ _ ((extDeriv X E 1).coefficient p), hS,
    ContinuousLinearMap.id_comp]

end HomogeneousSymbol

namespace ClassicalSymbol

/-! ### The curl on $`\mathbb{R}^3` -/

variable {n : ℕ} [Fact (finrank ℝ (CoordinateSpace n) = 3)]
  (o : Orientation ℝ (CoordinateSpace n) (Fin 3))

/-- The symbol $`\xi \mapsto i \star (\xi \wedge \cdot)` of the curl, as a real-linear function of
the covector. -/
private def curlLinear :
    CoordinateSpace n →L[ℝ] (WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace n))) →L[ℂ]
      WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace n)))) :=
  Complex.I • ((ContinuousLinearMap.complexifyL2ₗᵢ _ _).toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        LinearMap.llcomp ℝ _ _ _
          (o.hodgeStar (k := 1 + 1) (l := 1)
            (Fact.out : finrank ℝ (CoordinateSpace n) = 3).symm).toLinearMap ∘ₗ
          ExteriorAlgebra.wedgeLeftₗ ℝ (CoordinateSpace n) 1))

private theorem curlLinear_apply (ξ : CoordinateSpace n) :
    curlLinear o ξ = Complex.I • (LinearMap.toContinuousLinearMap
      ((o.hodgeStar (k := 1 + 1) (l := 1)
          (Fact.out : finrank ℝ (CoordinateSpace n) = 3).symm).toLinearMap ∘ₗ
        ExteriorAlgebra.wedgeLeft ξ 1)).complexifyL2 := by
  simp [curlLinear, LinearMap.llcomp_apply']

/-- *The curl* on the oriented three-dimensional coordinate space, acting on functions with values
in complex $`1`-forms: the classical symbol of order $`1` of
$`\operatorname{curl} u = \sum_j \star (e_j \wedge \partial_j u)`
({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_curl`), with principal symbol
{name}`HomogeneousSymbol.curl` ({forward}`TauCeti.ClassicalSymbol.principal_curl`). -/
def curl : ClassicalSymbol n (WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace n))))
    (WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace n)))) 1 :=
  ofLinear (curlLinear o)

/-- The principal symbol of the curl is $`i \star (\xi \wedge \cdot)`, the symbol
$`i \xi \times \cdot`. -/
@[simp]
theorem principal_curl : (curl o).principal = HomogeneousSymbol.curl _ _ o := by
  rw [curl, principal_ofLinear]
  ext1
  funext p
  rw [HomogeneousSymbol.coefficient_ofLinear, HomogeneousSymbol.coefficient_curl,
    curlLinear_apply]

/-- The full symbol of the curl is $`i \star (\xi \wedge \cdot)`, the symbol $`i \xi \times \cdot`,
at every point.
-/
@[simp]
theorem coefficient_toSymbol_curl (p : CoordinateSpace n × CoordinateSpace n) :
    (curl o).toSymbol.coefficient p = Complex.I • (LinearMap.toContinuousLinearMap
      ((o.hodgeStar (k := 1 + 1) (l := 1)
          (Fact.out : finrank ℝ (CoordinateSpace n) = 3).symm).toLinearMap ∘ₗ
        ExteriorAlgebra.wedgeLeft p.2 1)).complexifyL2 := by
  rw [curl, coefficient_toSymbol_ofLinear, curlLinear_apply o]

/-- *The curl is a pseudodifferential operator*: on Schwartz input the quantization of
{name}`ClassicalSymbol.curl` is the curl $`u \mapsto \sum_j \star (e_j \wedge \partial_j u)`, with
no smoothing remainder. -/
theorem quantizeSchwartzValue_curl
    (u : 𝓢(CoordinateSpace n, WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace n)))))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (curl o).toSymbol.coefficient u x =
      ∑ j, (LinearMap.toContinuousLinearMap
        ((o.hodgeStar (k := 1 + 1) (l := 1)
            (Fact.out : finrank ℝ (CoordinateSpace n) = 3).symm).toLinearMap ∘ₗ
          ExteriorAlgebra.wedgeLeft (EuclideanSpace.single j 1 : CoordinateSpace n) 1)).complexifyL2
            (∂_{(EuclideanSpace.single j 1 : CoordinateSpace n)} u x) := by
  rw [curl, quantizeSchwartzValue_ofLinear, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [curlLinear_apply o, smul_apply, smul_smul]
  simp

/-- *The curl is not elliptic.* -/
theorem not_isElliptic_curl : ¬ (curl o).IsElliptic := by
  rw [isElliptic_def, principal_curl]
  exact HomogeneousSymbol.not_isElliptic_curl o

end ClassicalSymbol

end TauCeti
