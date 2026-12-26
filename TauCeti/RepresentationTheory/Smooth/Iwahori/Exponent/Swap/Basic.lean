/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.RepresentationTheory.Iwahori.Basic
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
import TauCeti.RepresentationTheory.Smooth.Iwahori.SwapAverage
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjacent-swap nonvanishing for pro-$`p` Iwahori exponents

Let $`K` be a valued field with valuation subring $`\mathcal{O}`, $`m` a finite linear order, and
$`I_1 \subseteq \operatorname{GL}_m(K)` the image of $`\operatorname{iwahoriOne}(m, \mathcal{O})`.

## Main results

* {forward}`Representation.IsExponent.map_apply_permutationGL_swap_smoothAverage_ne_zero`: combining
  the adjacent-swap averaging drop
  ({name (full := Representation.map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit)}`map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit`)
  with the pro-$`p` Iwahori quadratic relation yields nonvanishing of
  $`\mathcal{l} (\rho s (e_{I_1} y))` when $`\mathcal{l} y = 0` and $`\ell(\rho(s, y)) \ne 0` for
  $`y = \rho(\operatorname{permutationGL}((\sigma s)^{-1}), x)` ($`x \in V^{I_1}`,
  $`s = \operatorname{permutationGL}(\operatorname{swap}(a, b))`, $`a \lessdot b`).

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from the file src/Lib/LocalGL/Iwahori/SortedExponents.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  the source's corresponding nonvanishing theorem for the swapped compact mean.
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V W m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W}

/-- If {lean}`ℓ` is a pro-$`p` Iwahori exponent, {lean}`x` is $`I_1`-fixed, {lean}`a ⋖ b`, and
{lean}`σ : Equiv.Perm m`, then vanishing of {lean}`ℓ` at
$`y = \rho(\operatorname{permutationGL}((\sigma \cdot \operatorname{swap}(a, b))^{-1}), x)` together
with $`\mathcal{l}(\rho(\operatorname{permutationGL}(\operatorname{swap}(a, b)), y)) \ne 0` implies
$`\mathcal{l}(\rho(\operatorname{permutationGL}(\operatorname{swap}(a, b)), e_{I_1}(y))) \ne 0`.
-/
theorem IsExponent.map_apply_permutationGL_swap_smoothAverage_ne_zero
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {σ : Equiv.Perm m} {a b : m} (hab : a ⋖ b)
    (hzero : ℓ (ρ (TauCeti.permutationGL (σ * Equiv.swap a b)⁻¹) x) = 0)
    (hne : ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b))
      (ρ (TauCeti.permutationGL (σ * Equiv.swap a b)⁻¹) x)) ≠ 0) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
          (ρ (TauCeti.permutationGL (σ * Equiv.swap a b)⁻¹) x))) ≠ 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain hlt | hgt := ((σ * Equiv.swap a b).injective.ne hab.ne).lt_or_gt
  · rwa [map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hab ℓ
      (fun g hg v ↦ hℓ.map_apply_of_mem hg v)
      (fun r ↦ transvectionUnit_apply_permutationGL_inv_eq ρ hx hab.ne
        (.inr ⟨𝒪.valuation_le_one r, hlt⟩))]
  · have hdiag (u : Kˣ) (hu : Valued.v (u : K) = 1) :
        ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))
          (ρ (TauCeti.permutationGL (σ * Equiv.swap a b)⁻¹) x)) = 0 := by
      have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
      have hunit (i : m) : Valued.v (((Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-u⁻¹) *
          Pi.mulSingle (M := fun _ : m ↦ Kˣ) b u) i : Kˣ) : K) = 1 :=
        heq.eq_one_iff_eq_one.mpr
          (𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b
            (heq.eq_one_iff_eq_one.mp hu) i)
      rw [hℓ.map_apply_diagGL_of_valuation_eq (fun i j ↦ (hunit i).trans (hunit j).symm),
        hzero, smul_zero]
    have hquad := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage ρ hI hab ℓ 0
      (fun g hg v ↦ hℓ.map_apply_of_mem hg v)
      (fun r ↦ transvectionUnit_apply_permutationGL_inv_eq ρ hx hab.ne'
        (.inr ⟨𝒪.valuation_le_one r, hgt⟩))
      hdiag
    intro h0
    rw [h0] at hquad
    exact hne (by simpa using hquad.symm)

end Representation
