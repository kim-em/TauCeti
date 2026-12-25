/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic

import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.Topology.Algebra.Valued.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the tilt of $`\mathbb{C}_p` and on $`A_{\mathrm{inf}}`

Let $`G_p` be the absolute Galois group of $`\mathbb{Q}_p`, realised as the group of
$`\mathbb{Q}_p`-algebra automorphisms of {name}`PadicAlgCl` $`p`, act on $`\mathbb{C}_p` by the
continuous extensions of its elements. These are isometries, so $`G_p` acts on the ring of integers
$`O_C = {\mathcal{O}_{\mathbb{C}}}_p` ({name}`TauCeti.PadicComplexInt.instMulSemiringAction`), and
then by instances on the tilt $`O^\flat = \operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)`
({name}`PreTilt.instMulSemiringAction`), on its fraction field
$`C^\flat = \operatorname{Frac}(O^\flat)`, on $`A_{\mathrm{inf}} = W(O^\flat)` and on $`W(C^\flat)`,
commuting with the Witt-vector Frobenius; Fontaine's map $`\theta : A_{\mathrm{inf}} \to O_C` is
$`G_p`-equivariant ({name}`WittVector.fontaineTheta_smul`).

The cyclotomic character of the action on $`O_C` is the cyclotomic character
$`\chi : G_p \to \mathbb{Z}_p^x` of {name}`PadicAlgCl` $`p`, both being read off from the action on
the roots of unity of $`p`-power order, which lie in {name}`PadicAlgCl` $`p` and in $`O_C`. For a
compatible system $`\varepsilon \in O^\flat` of $`p`-power roots of unity
({name (scope := "TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem")}`PreTilt.exists_isPrimitiveRootSystem`)
and $`\mu = [\varepsilon] - 1`, the divisibility $`\mu^2 \mid g(\mu) - \chi(g) \mu` then follows
from {name}`PreTilt.mu_sq_dvd_smul_mu_sub`. That statement is proved for the valuation ring of the
norm valuation of a perfectoid field, which for $`\mathbb{C}_p` is $`{\mathcal{O}_{\mathbb{C}}}_p`
only up to the identity ring isomorphism {name}`PadicComplexInt.integerEquiv` of the two closed unit
balls; the proof transports it along this equivariant isomorphism
({name}`PadicComplexInt.integerEquiv_smul`).

## Main results

* {forward}`PadicComplex.cyclotomicCharacter_integer`: the cyclotomic character of the action of
  $`g \in G_p` on $`{\mathcal{O}_{\mathbb{C}}}_p` is the cyclotomic character $`\chi(g)`.
* {forward}`PadicComplex.mu_sq_dvd_smul_mu_sub`: $`\mu^2` divides $`g(\mu) - \chi(g) \mu` in
  $`A_{\mathrm{inf}}`.

## Provenance

{forward}`PadicComplex.mu_sq_dvd_smul_mu_sub` is the statement of the corresponding grh-lean lemma
in [src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean][DeRhamPeriods] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). The proof here was written independently of grh-lean's.

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).

[DeRhamPeriods]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open TauCeti.Perfectoid

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- The cyclotomic character of the action of
$`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` on
$`{\mathcal{O}_{\mathbb{C}}}_p` is the cyclotomic character $`\chi(g)` of {lean}`PadicAlgCl p`. -/
theorem cyclotomicCharacter_integer (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    cyclotomicCharacter 𝓞_ℂ_[p] p
        (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 𝓞_ℂ_[p] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv := by
  -- both characters agree with that of the action on `ℂ_p`, by naturality along the injective
  -- equivariant maps `𝓞_ℂ_[p] → ℂ_p` and `PadicAlgCl p → ℂ_p`
  refine (TauCeti.cyclotomicCharacter_eq_of_injective p (f := (𝓞_ℂ_[p]).subtype)
    Subtype.val_injective (h := MulSemiringAction.toRingEquiv _ ℂ_[p] g) (fun _ t _ ↦ by
      rw [MulSemiringAction.toRingEquiv_apply_apply, MulSemiringAction.toRingEquiv_apply_apply,
        ValuationSubring.subtype_apply, ValuationSubring.subtype_apply,
        TauCeti.PadicComplexInt.smul_eq_galoisEquiv, TauCeti.PadicComplexInt.galoisEquiv_apply_coe])
    fun h i ↦ ?_).symm.trans (TauCeti.cyclotomicCharacter_eq_of_injective p
      (f := UniformSpace.Completion.coeRingHom) (UniformSpace.Completion.coe_injective _)
      (fun _ t _ ↦ UniformSpace.Completion.algEquiv_smul_coe g t)
      fun _ i ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _)
  -- a primitive root of unity of `ℂ_p` has norm one, so it lies in `𝓞_ℂ_[p]`
  obtain ⟨ζ, hζ⟩ := h i
  exact ⟨⟨ζ, PadicComplexInt.mem_iff_norm_le_one.mpr
      (hζ.isOfFinOrder (pow_ne_zero i (Fact.out : p.Prime).ne_zero)).norm_eq_one.le⟩,
    hζ.of_map_of_injective (f := (𝓞_ℂ_[p]).subtype) Subtype.val_injective⟩

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, the
-- ring to which `PreTilt.mu_sq_dvd_smul_mu_sub` applies; without this it would be `𝓞_ℂ_[p]`,
-- the valuation ring of Mathlib's valuation `PadicComplex.valued`.
open scoped NormedField Valued in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- *$`\mu^2` divides $`g(\mu) - \chi(g) \mu` in $`A_{\mathrm{inf}}`* for every
$`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`, where $`\chi` is the
cyclotomic character and $`\mu = [\varepsilon] - 1` for a compatible system {lean}`ε` of
{lean}`p`-power roots of unity in the tilt of $`{\mathcal{O}_{\mathbb{C}}}_p`. -/
theorem mu_sq_dvd_smul_mu_sub (ε : PreTilt 𝓞_ℂ_[p] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm ε)) p)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    mu p ε ^ 2 ∣ g • mu p ε - TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv) * mu p ε := by
  set e := PadicComplexInt.integerEquiv p
  have : Fact ¬IsUnit (p : 𝒪[ℂ_[p]]) := ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
    (by simpa only [map_natCast] using h.map e.symm.toRingHom)⟩
  -- move `ε` to the tilt of `𝒪[ℂ_[p]]`, apply the general statement there, and move back
  set E := PreTilt.mapEquiv p e
  have hε' : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[ℂ_[p]] p) p).symm (E ε))) p := by
    rw [PreTilt.mapEquiv_apply, ← RingHom.map_frobeniusEquiv_symm, PreTilt.untilt_natural]
    exact hε.map_of_injective e.injective
  have hχ : cyclotomicCharacter 𝒪[ℂ_[p]] p
      (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 𝒪[ℂ_[p]] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv :=
    (TauCeti.cyclotomicCharacter_eq_of_injective p (f := e.toRingHom) e.injective
      (fun _ t _ ↦ (PadicComplexInt.integerEquiv_smul g t).symm)
      fun H i ↦ let ⟨ζ, hζ⟩ := H i; ⟨e.symm ζ, hζ.map_of_injective e.symm.injective⟩).trans
      (cyclotomicCharacter_integer p g)
  have hmap (h : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PreTilt 𝒪[ℂ_[p]] p) :
      (E.symm : PreTilt 𝒪[ℂ_[p]] p →+* PreTilt 𝓞_ℂ_[p] p) (h • x) = h • E.symm x := by
    rw [RingHom.coe_coe, PreTilt.mapEquiv_symm, PreTilt.mapEquiv_apply,
      PreTilt.mapEquiv_apply]
    exact PreTilt.map_smul_of_map_smul PadicComplexInt.integerEquiv_symm_smul h x
  have key := map_dvd (WittVector.map (E.symm : PreTilt 𝒪[ℂ_[p]] p →+* PreTilt 𝓞_ℂ_[p] p))
    (PreTilt.mu_sq_dvd_smul_mu_sub (C := ℂ_[p]) (E ε) hε' g)
  rw [hχ] at key
  simpa only [map_pow, map_sub, map_mul, mu_eq, map_one, WittVector.map_teichmuller,
    WittVector.map_smul_of_map_smul hmap, TauCeti.WittVector.map_padicIntHom,
    RingHom.coe_coe, RingEquiv.symm_apply_apply] using key

end NormValuation

end PadicComplex
