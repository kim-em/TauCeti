/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak homotopy equivalence of the mapping-path inclusion

For any continuous map $`f : C(B, K)`, the constant-path inclusion
{name}`TauCeti.MappingPathSpace.incl` applied to $`f`, a map in
$`C(B, \operatorname{MappingPathSpace}(f))` is the forward map of the homotopy equivalence
{name}`TauCeti.MappingPathSpace.homotopyEquiv` applied to $`f`, and is therefore a weak homotopy
equivalence.

## Main results

* {forward}`TauCeti.MappingPathSpace.isWeakHomotopyEquivalence_incl`:
  {name (full := TauCeti.MappingPathSpace.incl)}`MappingPathSpace.incl` applied to $`f` is a weak
  homotopy equivalence for every continuous map $`f`.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

universe u v

namespace TauCeti.MappingPathSpace

/-- {name}`MappingPathSpace.incl` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_incl {B : Type u} {K : Type v}
    [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K)) :
    (incl f).IsWeakHomotopyEquivalence := by
  convert (homotopyEquiv f).isWeakHomotopyEquivalence using 1
  ext x : 1
  exact (homotopyEquiv_apply f x).symm

end TauCeti.MappingPathSpace
