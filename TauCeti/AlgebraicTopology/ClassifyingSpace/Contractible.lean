/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.ClassifyingSpace.WeakContractibility
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import scripts.DocRoles

set_option doc.verso true

/-!
# Milnor's countable join and classifying space of a trivial group are contractible

The countable join {forward_lean (ns := TauCeti)}`universalGSpace G` of a nonempty type $`G` is
weakly contractible ({name}`TauCeti.subsingleton_homotopyGroup_universalGSpace`) and carries a CW
structure, so it is contractible by Whitehead's theorem
({forward}`TauCeti.instContractibleSpaceUniversalGSpace`). When $`G` is a trivial group, the orbit
map $`\operatorname{classifyingSpaceProj}(G)` is a homeomorphism
({name}`TauCeti.universalGSpaceHomeomorphClassifyingSpace`), so
$`\operatorname{classifyingSpace}(G)` is contractible as well
({forward}`TauCeti.instContractibleSpaceClassifyingSpace`).

## References

* J. Milnor, _Construction of universal bundles, II_, Ann. of Math. 63 (1956), 430--436.
-/

public section

namespace TauCeti

universe u

/-- *Milnor's countable join is contractible*: it is weakly contractible, and it has CW type
through its CW structure whose cells are the simplices of the countable join, so Whitehead's
theorem applies. -/
instance instContractibleSpaceUniversalGSpace (G : Type u) [Nonempty G] :
    ContractibleSpace (universalGSpace G) :=
  contractibleSpace_of_subsingleton_homotopyGroup (Classical.arbitrary _)
    (subsingleton_homotopyGroup_universalGSpace G · _)

/-- *The classifying space of a trivial group is contractible*, being homeomorphic to Milnor's
contractible countable join {lean}`universalGSpace G`. -/
instance instContractibleSpaceClassifyingSpace (G : Type u) [Group G] [Subsingleton G] :
    ContractibleSpace (classifyingSpace G) :=
  (universalGSpaceHomeomorphClassifyingSpace G).symm.contractibleSpace

end TauCeti
