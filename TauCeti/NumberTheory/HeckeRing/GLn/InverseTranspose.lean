/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse-transpose duality for indicator Hecke operators of $`\operatorname{GL}_n`

Let $`R` be a commutative ring with an algebra map to a field $`K`, and let
$`K_0 = \operatorname{integralGL}(R, K, \operatorname{Fin}(n))`. The inverse-transpose automorphism
$`\theta(g) = (g^{-1})^T` ({name}`Matrix.GeneralLinearGroup.inverseTranspose`) preserves $`K_0`.
Consequently, if a set $`S'` is stable under right multiplication by $`K_0` and
$`g \mapsto c^{-1} \cdot \theta(g)` pulls $`S'` back to $`S`, then on any representation $`\rho` of
$`\operatorname{GL}_n(K)` and any $`K_0`-invariant vector $`v`, the Hecke operator of
$`\operatorname{indicator}_S(1)` for $`\rho \circ \theta` equals $`\rho c` applied to the Hecke
operator of $`\operatorname{indicator}_{S'}(1)` for $`\rho`.

## Main results

* {forward}`Representation.heckeOperator_comp_inverseTranspose_indicator`: inverse-transpose duality
  for right-$`\operatorname{GL}_n(R)`-invariant indicator Hecke operators on
  $`\operatorname{GL}_n(R)`-invariant vectors.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), Chapter 3.

## Provenance

Extracted as a general indicator-duality lemma from grh-lean (https://github.com/lsernau/grh-lean at
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), file [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean][HeckeDegrees] (the source's
partial Hecke duality lemma), generalized to arbitrary right-$`\operatorname{GL}_n(R)`-invariant
indicator functions and representations over any commutative semiring $`A`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeDegrees]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
-/

public section

open Matrix TauCeti HeckeRing.GLn

namespace Representation

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- *Inverse-transpose duality for right-$`\operatorname{GL}_n(R)`-invariant indicator Hecke
operators.* If {lean}`S'` is stable under right multiplication by {lean}`integralGL R K (Fin n)` and
$`g \mapsto c^{-1} \cdot (g^{-1})^T` pulls {lean}`S'` back to {lean}`S`, then on any
$`\operatorname{GL}_n(R)`-invariant vector {lean}`v`, the Hecke operator of
$`\operatorname{indicator}_S(1)` for $`\rho \circ \theta` equals {lean}`ρ c` applied to the Hecke
operator of $`\operatorname{indicator}_{S'}(1)` for {lean}`ρ`. -/
theorem heckeOperator_comp_inverseTranspose_indicator
    (ρ : Representation A (GL (Fin n) K) W) {S S' : Set (GL (Fin n) K)}
    (hS'_right : ∀ g, ∀ k ∈ integralGL R K (Fin n), g * k ∈ S' ↔ g ∈ S')
    (c : GL (Fin n) K)
    (hS : ∀ g : GL (Fin n) K, c⁻¹ * GeneralLinearGroup.inverseTranspose g ∈ S' ↔ g ∈ S)
    {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.heckeOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (S.indicator 1) v =
      ρ c (ρ.heckeOperator (integralGL R K (Fin n)) (S'.indicator 1) v) := by
  classical
  have hcomap : (integralGL R K (Fin n)).comap GeneralLinearGroup.inverseTranspose.toMonoidHom =
      integralGL R K (Fin n) := by
    ext g; exact inverseTranspose_mem_integralGL_iff
  have hfun : (fun g : GL (Fin n) K ↦
      S'.indicator (1 : GL (Fin n) K → A)
        (c⁻¹ * GeneralLinearGroup.inverseTranspose.toMonoidHom g)) =
      S.indicator 1 := by
    ext g
    simp [Set.indicator_apply, hS g]
  have h := Representation.heckeOperator_comp_apply_inv_mul (ρ := ρ) (K := integralGL R K (Fin n))
    (f := S'.indicator (1 : GL (Fin n) K → A))
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    (QuotientGroup.mk_surjective.comp GeneralLinearGroup.inverseTranspose.surjective)
    (fun g k hk ↦ by simp [Set.indicator_apply, hS'_right g k hk]) hv c
  rwa [hcomap, hfun] at h

end Representation
