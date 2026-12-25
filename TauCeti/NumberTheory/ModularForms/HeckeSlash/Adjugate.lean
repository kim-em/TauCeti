/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic
public import TauCeti.NumberTheory.ModularForms.SlashAdjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjugates of the Hecke coset representatives

{name}`HeckeRing.GL2.heckeSlashSum` sums $`f \mid[k] a_v` over
$`a_v = \operatorname{rightCosetRep}(D, v) = \delta(\tau_v^{-1})`, where $`\delta` represents the
double coset and $`\tau_v` runs over $`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)`. Moving
that sum across the Petersson pairing replaces each $`a_v` by its main involution
$`a_v^{\iota} = \operatorname{adjugate}(a_v)`
({name (scope := "TauCeti.NumberTheory.ModularForms.Petersson.Adjoint")}`UpperHalfPlane.peterssonInner_sum_slash_left_adjugate`),
and the resulting pairing is an integral of $`g \mid[k] a_v^{\iota}` over a translate of a
fundamental domain — one integrand per $`v`.

This file records the fact that collapses those integrands to one. The adjugate is
_anti_-multiplicative, so

```
aᵥ^ι = (δ τᵥ⁻¹)^ι = (τᵥ⁻¹)^ι δ^ι = τᵥ δ^ι
```

as soon as $`\tau_v` has determinant one, and the left factor lies in $`\Gamma_2`. A function
invariant under the weight-$`k` slash action of that factor therefore does not see it:
$`g \mid[k] a_v^{\iota} = g \mid[k] \delta^{\iota}` for every $`v`. That is exactly the constancy
hypothesis of
{name (scope := "TauCeti.NumberTheory.ModularForms.Petersson.Adjoint")}`UpperHalfPlane.peterssonInner_sum_slash_left_adjugate_biUnion`,
which is what lets the translated pairings reassemble into a single one.

## Main results

* {forward}`HeckeRing.GL2.adjugate_rightCosetRep`: $`a_v^{\iota} = \tau_v \delta^{\iota}`, the
  adjugate of a right-coset representative split off from the adjugate of the double-coset
  representative.
* {forward}`HeckeRing.GL2.slash_adjugate_rightCosetRep`: consequently
  $`g \mid[k] a_v^{\iota} = g \mid[k] \delta^{\iota}` for a $`g` invariant under $`\tau_v`,
  independent of $`v`.

Both are stated at a single $`v`, with the determinant and invariance hypotheses asked of $`\tau_v`
alone. A caller quantifying over $`v` — which is what the aggregate identity needs — supplies them
from whatever it knows about $`\Gamma_2`, and {name}`HeckeCoset` itself puts no condition on its
subgroups.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Chapter 3.
* The AINTLIB LeanModularForms project,
  {url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`, commit
  [6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59], Apache-2.0 —
  [HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean][SummandAdjoint] proves the corresponding
  statements (the source's lemma slash\_peterssonAdj\_glMap\_T\_p\_upper\_eq\_slash\_T\_p\_lower,
  :716, and its $`M_{\infty}` companion) for the concrete $`T_p` family on $`\Gamma_1(N)`, one
  matrix at a time. Here the double coset is abstract, so the anti-multiplicativity of the adjugate
  does the work that explicit matrices do there.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[SummandAdjoint]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean
-/

public section

noncomputable section

open Matrix UpperHalfPlane DoubleCoset

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂)

/-- *The adjugate of a right-coset representative peels off a {lean}`Γ₂`-element on the left.* The
adjugate is anti-multiplicative and inverts a determinant-one matrix, so
$`(\delta \tau_v^{-1})^{\iota} = \tau_v \cdot \delta^{\iota}`.

The determinant hypothesis is asked of $`\tau_v` alone, not of {lean}`Γ₂`: the statement is about
one {lean}`v`, and {name}`HeckeCoset` puts no condition on its subgroups. A caller quantifying over
{lean}`v` supplies it from whatever it knows about {lean}`Γ₂`. -/
theorem adjugate_rightCosetRep (v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)
    (hdet : ((((v.out : Γ₂) : GL (Fin 2) ℚ)) : Matrix (Fin 2) (Fin 2) ℚ).det = 1) :
    (rightCosetRep D v).adjugate =
      ((v.out : Γ₂) : GL (Fin 2) ℚ) * (D.out : GL (Fin 2) ℚ).adjugate := by
  have hinv : (((((v.out : Γ₂) : GL (Fin 2) ℚ))⁻¹ : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hdet, Ring.inverse_one]
  rw [rightCosetRep_def, GeneralLinearGroup.adjugate_mul_distrib,
    GeneralLinearGroup.adjugate_eq_inv_iff.mpr hinv, inv_inv]

/-- *A {lean}`Γ₂`-invariant function does not see which right-coset representative it is slashed by,
once the adjugate is taken*: $`g \mid[k] a_v^{\iota} = g \mid[k] \delta^{\iota}` for every
{lean}`v`.

This is the constancy that
{name (scope := "TauCeti.NumberTheory.ModularForms.Petersson.Adjoint")}`UpperHalfPlane.peterssonInner_sum_slash_left_adjugate_biUnion`
asks for, and the reason a Hecke operator's translated pairings reassemble into one. -/
theorem slash_adjugate_rightCosetRep (v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)
    (hdet : ((((v.out : Γ₂) : GL (Fin 2) ℚ)) : Matrix (Fin 2) (Fin 2) ℚ).det = 1)
    {g : ℍ → ℂ} (hg : g ∣[k] ((v.out : Γ₂) : GL (Fin 2) ℚ) = g) :
    g ∣[k] (rightCosetRep D v).adjugate = g ∣[k] (D.out : GL (Fin 2) ℚ).adjugate := by
  rw [adjugate_rightCosetRep D v hdet, SlashAction.slash_mul, hg]

end HeckeRing.GL2
