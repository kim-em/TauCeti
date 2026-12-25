/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue
import scripts.DocRoles

set_option doc.verso true

/-!
# Triviality of $`\varphi^n \circ g` on the Witt residue specialization for
$`{\mathcal{O}_{\mathbb{C}}}_p`

For a $`K`-algebra equivalence $`g` from {name}`PadicAlgCl` $`p` to itself whose inverse $`g^{-1}`
is a Frobenius for $`p^n` on the valuation ring of {name}`PadicAlgCl` $`p`, the composite
$`\varphi^n \circ g` acts trivially on the image of
$`A_{\inf} = W(\operatorname{PreTilt}(\mathcal{O}_{\mathbb{C}_p}, p))` in
$`W(\operatorname{ResidueField}(\mathcal{O}_{\mathbb{C}_p}))`.

## Main results

* {forward}`TauCeti.PadicComplexInt.map_residue_iterate_frobenius_galoisEquiv`: $`\varphi^n \circ g`
  acts trivially on the Witt residue specialization of
  $`W(\operatorname{PreTilt}(\mathcal{O}_{\mathbb{C}_p}, p))` when $`g^{-1}` is a Frobenius for
  $`p^n`.

## Provenance

Adapted from grh-lean's lemma on the Witt residue action of a Frobenius element in
[src/Lib/PadicHodge/PeriodRings/Ainf.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/PadicHodge/PeriodRings/Ainf.lean)
in grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994), §2.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.PadicComplexInt

/-- If $`g^{-1}` is a Frobenius for $`p^n` on the valuation ring of {lean}`PadicAlgCl p`, then
$`\varphi^n \circ g` acts trivially on the image of
$`A_{\inf} = W(\operatorname{PreTilt}(\mathcal{O}_{\mathbb{C}_p}, p))` in
$`W(\operatorname{ResidueField}(\mathcal{O}_{\mathbb{C}_p}))`. -/
theorem map_residue_iterate_frobenius_galoisEquiv {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p} {n : ℕ}
    (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ n) g⁻¹)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) ((WittVector.frobenius (p := p))^[n]
        (WittVector.map
          (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) w)) =
      WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) w :=
  WittVector.map_residue_iterate_frobenius_map (fun a ↦ by
    simpa only [RingEquiv.symm_apply_apply, RingHom.coe_coe] using
      galoisEquiv_symm_sub_pow_mem_maximalIdeal hg (galoisEquiv g a)) w

end TauCeti.PadicComplexInt
