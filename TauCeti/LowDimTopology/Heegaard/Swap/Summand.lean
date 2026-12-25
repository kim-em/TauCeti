/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Summand
public import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchanging $`\alpha` and $`\beta`, curve homology and the $`\varepsilon`-classes

Exchanging the roles of the $`\alpha`- and $`\beta`-curves of a pointed Heegaard diagram of $`Y`
({name}`TauCeti.HeegaardRegionSystem.swap`) gives a diagram of $`-Y`, which has the same first
homology as $`Y`. This file shows that on the incidence data the exchange identifies the groups
{name}`TauCeti.HeegaardRegionSystem.CurveHomology` in which the classes $`\varepsilon(x, y)` live,
reverses the classes themselves, and identifies the $`\varepsilon`-classes of generators of the two
diagrams.

*Curve homology.* A $`1`-chain on $`\alpha \cup \beta` is a pair of coefficient functions, one on
the $`\alpha`-arcs and one on the $`\beta`-arcs. Exchanging the two ({name}`Prod.swap`) is the same
$`1`-chain read in the exchanged diagram, whose $`\alpha`-arcs are the $`\beta`-arcs of the original
one. It keeps the boundary, exchanges the $`\alpha`- and $`\beta`-parts of the boundaries of domains
({forward}`TauCeti.HeegaardRegionSystem.domainBoundary_swap`) and of the combinations of whole
curves, so it carries cycles and relations exactly onto cycles and relations
({forward}`TauCeti.HeegaardRegionSystem.swap_mem_arcCycles_swap_iff`,
{forward}`TauCeti.HeegaardRegionSystem.swap_mem_arcRelations_swap_iff`), and identifies the two
curve homology groups ({forward}`TauCeti.HeegaardRegionSystem.swapCurveHomologyEquiv`).

*The classes $`\varepsilon`.* A chain connecting $`x` to $`y` runs from $`x` to $`y` along $`\alpha`
and back along $`\beta`. In the exchanged diagram the class $`\varepsilon(x, y)` is formed by
running from $`x` to $`y` along the old $`\beta`-curves and back along the old $`\alpha`-curves,
which is the old loop for $`\varepsilon(y, x)`: the exchanged reversed chain connects $`x` to $`y`
in the exchanged diagram ({forward}`TauCeti.HeegaardRegionSystem.IsConnectingChain.swap`). So the
class $`\varepsilon(x, y)` of the exchanged diagram is the image of
$`\varepsilon(y, x) = -\varepsilon(x, y)`
({forward}`TauCeti.HeegaardRegionSystem.epsilon_swapGeneratorEquiv`). In particular the exchange
preserves and reflects lying in the same $`\varepsilon`-class, and identifies the
$`\varepsilon`-classes of the two diagrams
({forward}`TauCeti.HeegaardRegionSystem.swapEpsilonClassEquiv`), reversing their differences
({forward}`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_swapEpsilonClassEquiv`). On an actual
diagram $`\varepsilon(x, y)` is the Poincaré dual of $`s_z(y) - s_z(x)`, so the
$`\varepsilon`-classes are the spin^c structures represented by generators, and this matches those
of $`Y` and of $`-Y` represented by the same generators.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.swapCurveHomologyEquiv`: the identification of the curve
  homology groups of a diagram and of the diagram with $`\alpha` and $`\beta` exchanged.
* {forward}`TauCeti.HeegaardRegionSystem.swapEpsilonClassEquiv`: the identification of their
  $`\varepsilon`-classes.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.swap_mem_arcRelations_swap_iff`: a chain is a relation of
  the exchanged diagram exactly when the exchanged chain is a relation of the original one.
* {forward}`TauCeti.HeegaardRegionSystem.epsilon_swapGeneratorEquiv`: $`\varepsilon(x, y)` in the
  exchanged diagram is the image of $`\varepsilon(y, x)`.
* {forward}`TauCeti.HeegaardRegionSystem.epsilonClass_swapGeneratorEquiv_eq_iff`: the exchange
  preserves and reflects lying in the same $`\varepsilon`-class.
* {forward}`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_swapEpsilonClassEquiv`: the
  identification of $`\varepsilon`-classes reverses differences.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes $`\varepsilon(x, y)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. *159* (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 (the diagram
  $`(\Sigma, \beta, \alpha, z)` represents $`-Y`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Chain

/-- The boundary of a domain in the exchanged diagram is its boundary in the original one, with
the $`\alpha`- and $`\beta`-parts exchanged. -/
theorem domainBoundary_swap (D : Region → ℤ) :
    H.swap.domainBoundary D = (H.domainBoundary D).swap := by
  simp

variable {H}

/-- A chain read in the exchanged diagram, its $`\alpha`-part becoming its $`\beta`-part, is a cycle
exactly when it is a cycle of the original one. -/
theorem swap_mem_arcCycles_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.arcCycles ↔ c ∈ H.arcCycles := by
  simp only [mem_arcCycles_iff, Prod.fst_swap, Prod.snd_swap, alphaArcBoundary_swap,
    betaArcBoundary_swap]
  rw [add_comm]

/-- A chain read in the exchanged diagram is a combination of whole curves exactly when it is one in
the original diagram: the whole $`\alpha`-curves of either diagram are the whole $`\beta`-curves of
the other. -/
theorem swap_mem_curveCycles_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.curveCycles ↔ c ∈ H.curveCycles := by
  simp only [mem_curveCycles_iff, Prod.fst_swap, Prod.snd_swap, alphaArcBoundary_swap,
    betaArcBoundary_swap]
  exact and_comm

/-- *Relations of the exchanged diagram.* A chain read in the exchanged diagram is a relation
exactly when it is a relation of the original one: the domains are the same, with their boundaries
read in the exchanged diagram. -/
@[simp]
theorem swap_mem_arcRelations_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.arcRelations ↔ c ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff, domainBoundary_swap, ← Prod.swap_sub,
    swap_mem_curveCycles_swap_iff]

end Chain

section CurveHomology

/-- *Exchanging $`\alpha` and $`\beta` does not change curve homology.* Reading $`1`-cycles in the
exchanged diagram ({name}`Prod.swap`) identifies the group of a diagram in which the classes
$`\varepsilon` live with that of the diagram with $`\alpha` and $`\beta` exchanged. -/
noncomputable def swapCurveHomologyEquiv : H.CurveHomology ≃+ H.swap.CurveHomology :=
  AddEquiv.ofBijective
    (CurveHomology.map H H.swap
      (AddEquiv.prodComm (M := Point → ℤ) (N := Point → ℤ)).toAddMonoidHom
      (fun _ hc => by simpa using swap_mem_arcCycles_swap_iff.mpr hc)
      (fun _ hc => by simpa using swap_mem_arcRelations_swap_iff.mpr hc))
    ⟨CurveHomology.map_injective _ _ _ _ _ fun _ _ h =>
      swap_mem_arcRelations_swap_iff.mp (by simpa using h),
    fun a => by
      obtain ⟨e, rfl⟩ := CurveHomology.mk_surjective _ a
      -- Exchanging twice is the identity, so `e` is the reading of the exchanged cycle.
      have he : e.val.swap.swap ∈ H.swap.arcCycles := by
        simp
      refine ⟨CurveHomology.mk H ⟨_, swap_mem_arcCycles_swap_iff.mp he⟩, ?_⟩
      rw [CurveHomology.map_mk]
      exact congrArg (CurveHomology.mk H.swap) (Subtype.ext (by simp))⟩

/-- The identification sends the class of a cycle to the class of the same cycle read in the
exchanged diagram. -/
@[simp]
theorem swapCurveHomologyEquiv_mk (c : H.arcCycles) :
    H.swapCurveHomologyEquiv (CurveHomology.mk H c) =
      CurveHomology.mk H.swap
        ⟨c.val.swap, swap_mem_arcCycles_swap_iff.mpr c.property⟩ :=
  CurveHomology.map_mk _ _ _ _ _ c

/-- The inverse identification sends the class of a cycle of the exchanged diagram to the class
of the same cycle read in the original one. -/
@[simp]
theorem swapCurveHomologyEquiv_symm_mk (e : H.swap.arcCycles) :
    H.swapCurveHomologyEquiv.symm (CurveHomology.mk H.swap e) =
      CurveHomology.mk H ⟨e.val.swap, swap_mem_arcCycles_swap_iff.mp (by simp)⟩ := by
  rw [AddEquiv.symm_apply_eq, swapCurveHomologyEquiv_mk]
  exact congrArg (CurveHomology.mk H.swap) (Subtype.ext (by simp))

variable {H} in
/-- *Connecting chains of the exchanged diagram.* If {lean}`c` connects {lean}`x` to {lean}`y`,
running from {lean}`x` to {lean}`y` along $`\alpha` and back along $`\beta`, then the reversed chain
read in the exchanged diagram runs from {lean}`x` to {lean}`y` along the old $`\beta`-curves and
back along the old $`\alpha`-curves, so it connects {lean}`x` to {lean}`y` in the exchanged diagram.
-/
theorem IsConnectingChain.swap {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) :
    H.swap.IsConnectingChain (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y)
      (-c).swap := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp hc
  rw [isConnectingChain_iff]
  simp [hα, hβ]

/-- *Exchanging $`\alpha` and $`\beta` reverses the classes $`\varepsilon`*: the class
$`\varepsilon(x, y)` of the exchanged diagram is the image of
$`\varepsilon(y, x) = -\varepsilon(x, y)`. -/
@[simp]
theorem epsilon_swapGeneratorEquiv (x y : H.Generator) :
    H.swap.epsilon (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.swapCurveHomologyEquiv (H.epsilon y x) := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.swap.epsilon_eq, hc.neg.epsilon_eq, swapCurveHomologyEquiv_mk]

end CurveHomology

section EpsilonClass

/-- Exchanging $`\alpha` and $`\beta` does not change the $`\varepsilon`-classes: two generators lie
in the same class of the exchanged diagram exactly when they lie in the same class of the original
one. -/
@[simp]
theorem epsilonClass_swapGeneratorEquiv_eq_iff {x y : H.Generator} :
    H.swap.epsilonClass (H.swapGeneratorEquiv x) = H.swap.epsilonClass (H.swapGeneratorEquiv y) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilonClass_eq_epsilonClass_iff,
    epsilon_swapGeneratorEquiv, AddEquivClass.map_eq_zero_iff, ← neg_epsilon, neg_eq_zero]

/-- The identification of the $`\varepsilon`-classes of a diagram with those of the diagram with
$`\alpha` and $`\beta` exchanged, sending the class of $`x` to the class of the same generator of
the exchanged diagram. -/
noncomputable def swapEpsilonClassEquiv : H.EpsilonClass ≃ H.swap.EpsilonClass :=
  EpsilonClass.equivOfSurjective H.swapGeneratorEquiv
    (fun _ _ => H.epsilonClass_swapGeneratorEquiv_eq_iff)
    ((epsilonClass_surjective _).comp H.swapGeneratorEquiv.surjective)

/-- The identification sends the class of {lean}`x` to the class of the same generator of the
exchanged diagram. -/
@[simp]
theorem swapEpsilonClassEquiv_epsilonClass (x : H.Generator) :
    H.swapEpsilonClassEquiv (H.epsilonClass x) =
      H.swap.epsilonClass (H.swapGeneratorEquiv x) :=
  EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x

/-- *Exchanging $`\alpha` and $`\beta` reverses the differences of $`\varepsilon`-classes*: the
difference $`\varepsilon(c, d)` of the images of two $`\varepsilon`-classes is the image of their
difference $`\varepsilon(d, c)` in the other order. -/
@[simp]
theorem EpsilonClass.epsilon_swapEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon H.swap (H.swapEpsilonClassEquiv c) (H.swapEpsilonClassEquiv d) =
      H.swapCurveHomologyEquiv (EpsilonClass.epsilon H d c) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => simp

end EpsilonClass

end HeegaardRegionSystem

end TauCeti
