/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.IndEtale.Normal
public import TauCeti.RingTheory.StrictHenselization.IndEtale
public import TauCeti.RingTheory.StrictHenselization.Local
import TauCeti.RingTheory.Localization.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict henselizations of normal domains

The strict henselization of a local ring that is an integrally closed domain is again an integrally
closed domain (Stacks, Lemma 10.156.6 (06DI)). More generally this holds for the colimit
$`\operatorname{algebra}(R, \Omega)` of the étale neighbourhoods of an integrally closed domain $`R`
pointed in any local ring $`\Omega`: that colimit is a local ring, ind-étale over $`R`, and a local
ring ind-étale over a normal domain is a normal domain
({name}`TauCeti.Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing`). Neither locality of $`R` nor
any Noetherian hypothesis is needed.

Normality cannot be weakened to $`R` being a domain: the local ring of the node $`y^2 = x^2(1 + x)`
at the origin is a domain, but in its strict henselization $`1 + x` acquires a square root $`s`, and
$`(y - xs)(y + xs) = 0` with neither factor zero.

## Main results

* {forward}`TauCeti.StrictHenselization.isDomain_algebra`: the strict henselization of a normal
  domain is a domain.
* {forward}`TauCeti.StrictHenselization.isIntegrallyClosed_algebra`: it is integrally closed.

## References

* [Stacks Project, Lemma 10.156.6 (06DI)](https://stacks.math.columbia.edu/tag/06DI)
-/

public section

open IsLocalRing

universe u

namespace TauCeti.StrictHenselization

variable (R Ω : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing Ω]
  [IsLocalRing Ω] [Algebra R Ω]

/-- *The strict henselization of a normal domain is a domain.* For an integrally closed domain
{lean}`R`, the colimit of the étale neighbourhoods of {lean}`R` pointed in a local ring {lean}`Ω` is
a domain; in particular so is the strict henselization of a local ring that is an integrally closed
domain. -/
@[stacks 06DI "strict henselization, domain part"]
instance isDomain_algebra : IsDomain (algebra R Ω) :=
  Algebra.IndEtale.isDomain_of_isLocalRing R (algebra R Ω)

/-- *The strict henselization of a normal domain is integrally closed.* For an integrally closed
domain {lean}`R`, the colimit of the étale neighbourhoods of {lean}`R` pointed in a local ring
{lean}`Ω` is an integrally closed domain; in particular so is the strict henselization of a local
ring that is an integrally closed domain. -/
@[stacks 06DI "strict henselization"]
instance isIntegrallyClosed_algebra : IsIntegrallyClosed (algebra R Ω) :=
  Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing R (algebra R Ω)

-- The colimit of the étale neighbourhoods of `ℤ` pointed in any field, such as an algebraic
-- closure of `𝔽_p`, is an integrally closed domain.
example (Ω : Type) [Field Ω] : IsDomain (algebra ℤ Ω) ∧ IsIntegrallyClosed (algebra ℤ Ω) :=
  ⟨inferInstance, inferInstance⟩

end TauCeti.StrictHenselization
