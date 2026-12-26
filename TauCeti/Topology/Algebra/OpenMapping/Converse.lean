/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
public import TauCeti.Topology.Algebra.ZeroSequenceOfUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# The remaining implications of Banach's theorem for Tate rings

Wedhorn's Theorem 6.16 says that, for an $`A`-linear map $`u : M \to N` out of a complete
first-countable module over a ring with a zero sequence of units, any two of _(a) $`N` is complete_,
_(b) $`u` is surjective_ and _(c) $`u` is open_ imply the third. That (a) and (b) imply (c) is
Henkel's open mapping theorem,
{name (scope := "TauCeti.Topology.Algebra.OpenMapping.Henkel")}`TauCeti.HasZeroSequenceOfUnits.isOpenMap`,
in the sibling file {module -checked}`TauCeti.Topology.Algebra.OpenMapping.Henkel`. The other two
implications are proved here.

Both rest on Mathlib's {name}`Submodule.eq_top_of_nonempty_interior'`: when zero is a limit of units
(the instance {name}`TauCeti.HasZeroSequenceOfUnits.nhdsWithin_isUnit_neBot`), a submodule with
nonempty interior is everything. An open linear map therefore has an open, hence full, range, so (c)
alone implies (b). A continuous open linear map is then an open quotient map, so its target is
complete by {name}`IsOpenQuotientMap.completeSpace`: (c) implies (a) for continuous $`u`.

## Main results

* {forward}`LinearMap.surjective_of_isOpenMap`: an open linear map is surjective.
* {forward}`LinearMap.completeSpace_of_isOpenMap`: a continuous open linear map out of a complete
  first-countable module has a complete target.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Theorem 6.16.
-/

public section

open Filter Topology
open scoped Uniformity

namespace LinearMap

variable {A : Type*} [Ring A] [TopologicalSpace A] [TauCeti.HasZeroSequenceOfUnits A]

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- *An open linear map is surjective* over a ring with a zero sequence of units
({cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Theorem 6.16, _(c) ⇒ (b)_). No topology on {lean}`M`
is involved beyond the openness of {lean}`f`. -/
theorem surjective_of_isOpenMap [TopologicalSpace M] [TopologicalSpace N] [ContinuousAdd N]
    [ContinuousSMul A N] (f : M →ₗ[A] N) (hf : IsOpenMap f) : Function.Surjective f := by
  -- The range is an open submodule, so it has nonempty interior.
  refine LinearMap.range_eq_top.mp <| Submodule.eq_top_of_nonempty_interior' _ ⟨0, ?_⟩
  rw [LinearMap.coe_range, hf.isOpen_range.interior_eq]
  exact ⟨0, map_zero f⟩

/-- *A continuous open linear map out of a complete first-countable module has a complete
target* over a ring with a zero sequence of units ({cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_],
Theorem 6.16, _(b) and (c) ⇒ (a)_). -/
theorem completeSpace_of_isOpenMap [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
    [(𝓤 M).IsCountablyGenerated] [UniformSpace N] [IsUniformAddGroup N] [ContinuousSMul A N]
    (f : M →ₗ[A] N) (hfc : Continuous f) (hf : IsOpenMap f) : CompleteSpace N :=
  -- `f` is surjective, hence an open quotient map out of a complete first-countable group.
  IsOpenQuotientMap.completeSpace (f := f) ⟨f.surjective_of_isOpenMap hf, hfc, hf⟩

end LinearMap
