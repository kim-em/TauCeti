/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit space of a representation

For a representation $`\rho` of a group $`G` on $`V`, {forward}`Representation.orbitRel` applied to
ρ is the equivalence relation on $`V` whose classes are the orbits $`\{\rho(g)(v) \mid g \in G\}`.
Its quotient {name}`Quotient` by {forward}`Representation.orbitRel` of ρ is the orbit space
$`V / G`, with the quotient topology when $`V` is a topological space.

The action of $`G` on $`V` through $`\rho` is not registered as a {name}`MulAction` instance, since
it would compete with other actions on $`V`: for instance the units $`k^x` of the scalars already
act on $`V` by scalar multiplication, and a representation of $`k^x` need not be that action. So
{forward}`Representation.orbitRel` applied to ρ is defined as Mathlib's {name}`MulAction.orbitRel`
for the action {name}`MulAction.compHom` on V through ρ ({forward}`Representation.orbitRel_eq`), and
the results below restate Mathlib's orbit-space topology for that action with hypotheses on $`\rho`
itself.

* When every $`\rho g` is continuous, the quotient map $`V \to V / G` is open
  ({forward}`Representation.isOpenQuotientMap_orbitRel_mk`), by
  {name}`MulAction.isOpenQuotientMap_quotientMk`. If moreover $`G` is finite, it is also closed
  ({forward}`Representation.isClosedMap_orbitRel_mk_of_finite`).
* When $`G` is a compact space and the action $`(g, v) \mapsto \rho g v` is jointly continuous, the
  quotient map is also closed and proper ({forward}`Representation.isClosedMap_orbitRel_mk`,
  {forward}`Representation.isProperMap_orbitRel_mk`), by
  {name}`MulAction.isClosedMap_quotientMk_of_compactSpace` and
  {name}`MulAction.isProperMap_quotientMk_of_compactSpace`. If moreover $`V` is Hausdorff, the
  action is proper, so the orbit space is Hausdorff
  ({forward}`Representation.t2Space_quotient_orbitRel`).

These are the facts behind the identification of the adjoint orbit space of a compact Lie group
with the quotient of the Lie algebra of a maximal torus by the Weyl group, in
{module -checked}`TauCeti.Geometry.Lie.Subgroup.Weyl.OrbitSpace`.

## References

* N. Bourbaki, _General Topology_, Chapter III, § 4, for quotients of spaces by compact groups.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-! ### The orbit relation -/

/-- *The orbit relation of a representation.* Two vectors are related when some group element
carries the second to the first; the classes are the orbits $`\{\rho(g)(v) \mid g \in G\}`. This is
{name}`MulAction.orbitRel` for the action {lean}`MulAction.compHom V ρ` of {lean}`G` through
{lean}`ρ`, so as there, $`v \approx w` means that $`v` lies in the orbit of $`w`. -/
def orbitRel : Setoid V :=
  letI := MulAction.compHom V ρ
  MulAction.orbitRel G V

/-- {lean}`Representation.orbitRel ρ` is Mathlib's {name}`MulAction.orbitRel` for the action
{lean}`MulAction.compHom V ρ` of {lean}`G` through {lean}`ρ`. -/
theorem orbitRel_eq :
    letI := MulAction.compHom V ρ
    ρ.orbitRel = MulAction.orbitRel G V :=
  (rfl)

theorem orbitRel_apply {v w : V} : ρ.orbitRel v w ↔ ∃ g : G, ρ g w = v :=
  Iff.rfl

/-- Two vectors have the same class in the orbit space exactly when some group element carries
the second to the first. -/
theorem orbitRel_mk_eq_mk_iff {v w : V} :
    Quotient.mk ρ.orbitRel v = Quotient.mk ρ.orbitRel w ↔ ∃ g : G, ρ g w = v :=
  Quotient.eq.trans ρ.orbitRel_apply

/-- The vector {lean}`ρ g v` has the class of {lean}`v` in the orbit space. -/
@[simp]
theorem orbitRel_mk_apply (g : G) (v : V) :
    Quotient.mk ρ.orbitRel (ρ g v) = Quotient.mk ρ.orbitRel v :=
  ρ.orbitRel_mk_eq_mk_iff.mpr ⟨g, rfl⟩

/-! ### Topology of the orbit space -/

section Topology

variable [TopologicalSpace V]

/-- *The orbit map of a representation by continuous operators is an open quotient map.* -/
theorem isOpenQuotientMap_orbitRel_mk (hρ : ∀ g : G, Continuous (ρ g)) :
    IsOpenQuotientMap (Quotient.mk ρ.orbitRel) :=
  letI := MulAction.compHom V ρ
  haveI : ContinuousConstSMul G V := ⟨hρ⟩
  MulAction.isOpenQuotientMap_quotientMk

section Compact

variable [TopologicalSpace G] [CompactSpace G]

/-- *The orbit map of a compact group is closed.* For a jointly continuous representation of a
compact group, the quotient map $`V \to V / G` is closed. -/
theorem isClosedMap_orbitRel_mk (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    IsClosedMap (Quotient.mk ρ.orbitRel) :=
  letI := MulAction.compHom V ρ
  haveI : ContinuousSMul G V := ⟨hρ⟩
  MulAction.isClosedMap_quotientMk_of_compactSpace

/-- *The orbit map of a compact group is proper.* For a jointly continuous representation of a
compact group, the quotient map $`V \to V / G` is proper. -/
theorem isProperMap_orbitRel_mk (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    IsProperMap (Quotient.mk ρ.orbitRel) :=
  letI := MulAction.compHom V ρ
  haveI : ContinuousSMul G V := ⟨hρ⟩
  MulAction.isProperMap_quotientMk_of_compactSpace

/-- *The orbit space of a compact group acting on a Hausdorff space is Hausdorff.* For a jointly
continuous representation of a compact group on a Hausdorff space, the orbit space $`V / G` is
Hausdorff. -/
theorem t2Space_quotient_orbitRel [T2Space V] (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    T2Space (Quotient ρ.orbitRel) :=
  letI := MulAction.compHom V ρ
  haveI : ContinuousSMul G V := ⟨hρ⟩
  haveI := TauCeti.properSMul_of_compactSpace G V
  t2Space_quotient_mulAction_of_properSMul

end Compact

/-- *The orbit map of a finite group is closed.* For a representation of a finite group by
continuous operators, the quotient map $`V \to V / G` is closed. This is the compact case
{name}`Representation.isClosedMap_orbitRel_mk` for the discrete topology on {lean}`G`. -/
theorem isClosedMap_orbitRel_mk_of_finite [Finite G] (hρ : ∀ g : G, Continuous (ρ g)) :
    IsClosedMap (Quotient.mk ρ.orbitRel) :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  ρ.isClosedMap_orbitRel_mk (continuous_prod_of_discrete_left.2 hρ)

end Topology

end Representation
