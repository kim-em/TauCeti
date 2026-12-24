/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.Filtration
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne

set_option doc.verso true

/-!
# The ideles of $`\mathbb{Q}` congruent to one modulo $`4` at $`2`

A check of the normalized Haar measure $`d^{\times}x` on the ideles of $`\mathbb{Q}`
({name}`TauCeti.GlobalNumberFields.ideleHaar`), which gives $`\mathbb{Z}_p^x` mass one at every
prime $`p`: the ideles with $`x_2 \in 1 + 4\mathbb{Z}_2`, $`x_p \in \mathbb{Z}_p^x` for odd $`p` and
$`x_{\infty} \in [1, e]` have mass $`1/2`, the index of $`1 + 4\mathbb{Z}_2` in $`\mathbb{Z}_2^x`
being $`(2 - 1) \cdot 2 = 2`. Measured with the form measure $`|dx/x|_2`, which gives
$`\mathbb{Z}_2^x` the mass $`1 - 2^{-1}`, the factor at $`2` is
$`(1 - 2^{-1})^{-1} \cdot 4^{-1} = 1/2`; without the convergence factor $`(1 - 2^{-1})^{-1}` it
would be $`1/4`.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain

namespace TauCeti.GlobalNumberFields

/-- *The ideles of $`\mathbb{Q}` congruent to one modulo $`4` at $`2`.* For the place $`v = (2)` of
$`\mathbb{Q}`, the ideles with $`x_2 \in U(\mathbb{Q}_2, 2) = 1 + 4\mathbb{Z}_2`,
$`x_p \in \mathbb{Z}_p^x` at every odd prime $`p` and $`x_{\infty} \in [1, e]` have $`d^{\times}x`
mass $`1/2`. -/
theorem ideleHaar_rat_unitFiltrationBox_two (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {2}) :
    ideleHaar ℚ (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing ℚ)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace ℚ x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.unitFiltrationBox ℚ v 2)) = 2⁻¹ := by
  let _ (w : HeightOneSpectrum (𝓞 ℚ)) : MeasurableSpace (w.adicCompletion ℚ) := borel _
  have _ (w : HeightOneSpectrum (𝓞 ℚ)) : BorelSpace (w.adicCompletion ℚ) := ⟨rfl⟩
  have hnorm : Ideal.absNorm v.asIdeal = 2 := by
    rw [hv, ← Nat.cast_ofNat,
      RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ)]
  rw [ideleHaar_preimage_prod, infiniteIdeleHaar_box_one_exp_one,
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ), pow_zero, one_mul,
    FiniteAdeleRing.haarMeasure_unitFiltrationBox_succ, hnorm]
  norm_num

end TauCeti.GlobalNumberFields
