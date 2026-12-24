/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of parameter-dependent symbols under linear maps of the coefficients

The image $`((x, \xi), z) \mapsto \Phi (a((x, \xi), z))` of a parameter-dependent symbol $`a` of
order $`m` under a continuous linear map $`\Phi` of the coefficient spaces is a parameter-dependent
symbol of the same order ({name}`TauCeti.ParameterSymbol.map`, defined in
{module}`TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Basic` next to the other pointwise
operations, whose order estimates it shares), the counterpart of {name}`TauCeti.Symbol.map`. The
main example is the scalar entry, the image of $`a` under {name}`TauCeti.Symbol.entryMap` of
$`\mathcal{l}` and $`e`, whose coefficient is
$`\mathcal{l} \circ a((x, \xi), z) \circ e` for a vector $`e` and a functional $`\mathcal{l}`: chart
quantizations between vector bundles act entry by entry
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev")}`TauCeti.sectionChartSobolevQuantization`),
so a parameter-dependent symbol with values in the continuous $`\mathbb{C}`-linear maps from $`V` to
$`W` enters them through its entries.

At each spectral parameter, the image is the image of the symbol at that parameter
({forward}`TauCeti.ParameterSymbol.toSymbol_map`).

## Main results

* {forward}`TauCeti.ParameterSymbol.coefficient_map_eq_zero_of_coefficient_eq_zero`: the image
  vanishes wherever the symbol does.
* {forward}`TauCeti.ParameterSymbol.map_inclusion`: the image commutes with raising the order.
* {forward}`TauCeti.ParameterSymbol.toSymbol_map`: taking the symbol at a spectral parameter
  commutes with the image.
-/

public section

namespace TauCeti

variable {n : ℕ}

namespace ParameterSymbol

variable {Λ : TopologicalSpace.Opens ℂ} {V W V' W' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {m : ℝ}

/-- The image under a continuous linear map of a parameter-dependent symbol vanishes wherever the
symbol does. -/
theorem coefficient_map_eq_zero_of_coefficient_eq_zero (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))
    {a : ParameterSymbol n Λ V W m} {p : (CoordinateSpace n × CoordinateSpace n) × ℂ}
    (ha : a.coefficient p = 0) : (a.map Φ).coefficient p = 0 := by
  rw [coefficient_map, ha, map_zero]

/-- Taking the image under a continuous linear map commutes with raising the order. -/
@[simp]
theorem map_inclusion (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) {m' : ℝ} (h : m ≤ m')
    (a : ParameterSymbol n Λ V W m) : (inclusion h a).map Φ = inclusion h (a.map Φ) :=
  ParameterSymbol.ext (funext fun p ↦ by simp)

/-- The symbol of the image at a spectral parameter is the image of the symbol at that
parameter. -/
@[simp]
theorem toSymbol_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m)
    (z : ℂ) : (a.map Φ).toSymbol z = (a.toSymbol z).map Φ :=
  Symbol.ext <| funext fun q ↦ by simp

end ParameterSymbol

end TauCeti
