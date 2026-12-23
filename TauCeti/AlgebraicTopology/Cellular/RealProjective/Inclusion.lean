/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectivity of the inclusion $`\mathrm{RP}^n \subseteq \mathrm{RP}^{n+1}`

The inclusion $`\operatorname{inclusion}(n) : \mathrm{RP}^n \to \mathrm{RP}^{n+1}` is the inclusion
of the $`n`-skeleton of the CW structure of $`\mathrm{RP}^{n+1}`
({name}`TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`). The inclusion of the
$`n`-skeleton is $`n`-connected, hence so is the inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}`
({forward}`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and restricting cohomology classes
from $`\mathrm{RP}^{n+1}` to $`\mathrm{RP}^n` is injective in every degree $`m \le n`, with any
coefficients ({forward}`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`).

The injectivity of restriction carries nonzero cup products from $`\mathrm{RP}^n` up to
$`\mathrm{RP}^{n+1}`, and down again in degrees at most $`n`, in the computation of the mod $`2`
cohomology ring of $`\mathrm{RP}^N`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.isNConnected_inclusion`: the inclusion is $`n`-connected.
* {forward}`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`: restriction from
  $`\mathrm{RP}^{n+1}` to $`\mathrm{RP}^n` is injective on cohomology in degrees $`m \le n`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- *The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` is {lean}`n`-connected*: it is the
inclusion of the {lean}`n`-skeleton of the CW structure of $`\mathrm{RP}^{n+1}`. -/
theorem isNConnected_inclusion : (inclusion n).IsNConnected n :=
  letI := cwComplex (n + 1)
  isNConnected_of_range_eq_skeletonLT (isClosedEmbedding_inclusion n).isEmbedding rfl
    (skeletonLT_eq_range_inclusion n).symm

/-- *Restriction from $`\mathrm{RP}^{n+1}` to $`\mathrm{RP}^n` is injective on cohomology up to
degree {lean}`n`*: for every coefficient ring {lean}`R`, every {lean}`R`-module {lean}`M` and every
$`m \le n`, the inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` induces a monomorphism
$`H^m(\mathrm{RP}^{n+1}; M) \to H^m(\mathrm{RP}^n; M)`. -/
theorem mono_singularCohomologyMap_inclusion (R : Type) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ n) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (inclusion n)) m) :=
  (isNConnected_inclusion n).mono_singularCohomologyMap R k M hm

end TauCeti.RealProjectiveSpace
