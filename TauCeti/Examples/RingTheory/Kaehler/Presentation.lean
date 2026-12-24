/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.Presentation

set_option doc.verso true

/-!
# The pullback of $`\Omega_{K/k}` does not generate $`\Omega_{X'/k}` for an inseparable extension

Over a nontrivial ring $`k` of characteristic $`p \ne 0` and for $`t : k`, let
$`K = k[y] / (y^p - t)` and $`X' = k[\tau, y] / (\tau^p - t, y^p - t)`. Then
$`\Omega_{K/k} = K\,dy`, while $`\Omega_{X'/k}` is free on $`d\tau, dy`
({name}`TauCeti.kaehlerDifferentialBasisPowSubC`), so the image $`dy` of the generator of
$`\Omega_{K/k}` does not span $`\Omega_{X'/k}`. Base change itself is still an isomorphism: for
$`k' = k[\tau] / (\tau^p - t)`, Mathlib's
{name (scope := "Mathlib.RingTheory.Kaehler.TensorProduct")}`KaehlerDifferential.tensorKaehlerEquiv`
identifies $`X' \otimes_K \Omega_{K/k}` with $`\Omega_{X'/k'}`.
-/

public section

open KaehlerDifferential MvPolynomial

namespace TauCeti.Examples

/-- *$`dy` does not span $`\Omega_{X'/k}`.* Over a nontrivial ring {lean}`k` of characteristic
$`p \ne 0` and for $`t : k`, the differentials of $`X' = k[\tau, y] / (\tau^p - t, y^p - t)` are
free on $`d\tau, dy` ({name}`kaehlerDifferentialBasisPowSubC`), so the single differential $`dy`,
the image of the generator of $`\Omega_{K/k}` for $`K = k[y] / (y^p - t)`, does not span
$`\Omega_{X'/k}`. -/
theorem span_D_ne_top_powSubCQuotient {k : Type*} [CommRing k] [Nontrivial k] {p : ℕ}
    [CharP k p] (hp : p ≠ 0) (t : k) :
    Submodule.span (PowSubCQuotient k p fun _ : Fin 2 ↦ t)
        {D k (PowSubCQuotient k p fun _ : Fin 2 ↦ t) (Ideal.Quotient.mk _ (X 1))} ≠ ⊤ := by
  have : Nontrivial (PowSubCQuotient k p fun _ : Fin 2 ↦ t) := PowSubCQuotient.nontrivial hp
  set b := kaehlerDifferentialBasisPowSubC k p fun _ : Fin 2 ↦ t
  intro htop
  have hmem : b 0 ∈ Submodule.span (PowSubCQuotient k p fun _ : Fin 2 ↦ t) {b 1} := by
    rw [kaehlerDifferentialBasisPowSubC_apply k p _ 1]
    exact htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have := congr(b.repr $hc 0)
  simp at this

end TauCeti.Examples
