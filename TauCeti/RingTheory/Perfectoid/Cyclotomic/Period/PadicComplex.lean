/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.Padic

import TauCeti.NumberTheory.Padics.Complex.Huber
import scripts.DocRoles

set_option doc.verso true

/-!
# $`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` as a period ring pair

For every prime $`p`, the ring of integers $`{\mathcal{O}_{\mathbb{C}}}_p` of $`\mathbb{C}_p` is
$`p`-adically complete and absolutely integrally closed, so its tilt
$`\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)` contains a primitive root system
$`\varepsilon`. With the $`W(\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p))`-algebra
structure given by Fontaine's map $`\theta`, the pair
$`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` satisfies
{name}`TauCeti.Perfectoid.IsPeriodRingPair`. The cyclotomic period $`\xi` associated to any such
system generates the kernel of $`\theta`.

## Main results

* {forward}`TauCeti.Perfectoid.IsPeriodRingPair.exists_padicComplex`: the concrete
  $`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` period ring pair witness for every prime $`p`.
* {forward}`TauCeti.PadicComplexInt.ker_fontaineTheta_eq_span_xi`: the cyclotomic $`\xi` generates
  the kernel of $`\theta`.

## Provenance

Adapted from the source's period ring pair theorem for $`{\mathcal{O}_{\mathbb{C}}}_p` in
[src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] of grh-lean
(<https://github.com/lsernau/grh-lean>, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.Perfectoid.IsPeriodRingPair

/-- The concrete $`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` period ring pair witness: for every
prime {lean}`p`, when $`{\mathcal{O}_{\mathbb{C}}}_p` is equipped with Fontaine's map
{lean}`WittVector.fontaineTheta 𝓞_ℂ_[p] p`, there exists $`\varepsilon` in {lean}`PreTilt 𝓞_ℂ_[p] p`
such that $`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` satisfies {name}`IsPeriodRingPair`. -/
theorem exists_padicComplex (p : ℕ) [Fact p.Prime]
    [Algebra (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p]]
    (hθ : algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p] =
      WittVector.fontaineTheta 𝓞_ℂ_[p] p) :
    ∃ ε : PreTilt 𝓞_ℂ_[p] p, IsPeriodRingPair ε 𝓞_ℂ_[p] ℂ_[p] := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[p]) (p := p)
  exact ⟨ε, of_fontaineTheta hθ ε hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    ℂ_[p] Subtype.val_injective⟩

end TauCeti.Perfectoid.IsPeriodRingPair

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- For a primitive compatible system of roots of unity in $`{\mathcal{O}_{\mathbb{C}}}_p`, the
cyclotomic period $`\xi` generates Fontaine's kernel. -/
theorem ker_fontaineTheta_eq_span_xi {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {xi p ε} := by
  -- The subring and the valuation subring have the same subtype. Use the instances
  -- registered for the valuation subring when the kernel theorem asks for subring instances.
  have : Fact ¬IsUnit (p : (𝓞_ℂ_[p]).toSubring) :=
    inferInstanceAs (Fact ¬IsUnit (p : 𝓞_ℂ_[p]))
  have : IsAdicComplete (Ideal.span {(p : (𝓞_ℂ_[p]).toSubring)}) (𝓞_ℂ_[p]).toSubring :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p])
  exact ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements isRingOfIntegralElements ε
    hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

end TauCeti.PadicComplexInt
