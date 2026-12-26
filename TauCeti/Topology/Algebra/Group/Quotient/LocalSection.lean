/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.FiberBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Local trivializations of quotient maps

Let $`\pi : G \to X` be a continuous map from a topological group whose fibres are the left cosets
of a subgroup $`K`, such as the quotient map $`G \to G / K` or the orbit map
$`g \mapsto g \cdot x_0` of an action, with $`K` the stabilizer of $`x_0`. A section $`s` of $`\pi`,
continuous on an open set $`U`, determines a local trivialization of $`\pi` over $`U` with fibre
$`K`. On the source {forward_lean}`π ⁻¹' U`, the fiber coordinate of an element $`g` is
$`s(\pi(g))^{-1} \cdot g`; its membership in $`K` follows from the section property. On the target
$`U \times \operatorname{univ}`, the inverse chart reconstructs $`g` as $`s(q) \cdot h`. The chart
intertwines right multiplication by $`K` on $`G` with right multiplication on the fibre.

This is the standard local product chart for a homogeneous space; see, for example, Husemoller's
_Fibre Bundles_, Chapter 4, and Steenrod, _The Topology of Fibre Bundles_, §7.

## Main definitions and results

* {forward}`Subgroup.localSectionTrivializationOfCosetFibers`: the local trivialization of a map
  whose fibres are the left cosets of $`K`, determined by a continuous local section.
* {forward}`Subgroup.localSectionTrivializationOfCosetFibers_apply_mul`: the chart intertwines right
  multiplication by $`K` on $`G` with right multiplication on the fibre.
* {forward}`Subgroup.localSectionTrivialization`: the case of the quotient map $`G \to G / H`.
-/

open Set Topology

public section

namespace Subgroup

variable {G : Type*} [Group G]

noncomputable section

section Projection

variable {X : Type*} {K : Subgroup G} {π : G → X} {U : Set X} {s : X → G}

@[to_additive]
private theorem map_mul_eq_of_localSection (hK : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ K)
    (hsec : ∀ q ∈ U, π (s q) = q) {q : X} (hq : q ∈ U) (h : K) : π (s q * h) = q :=
  ((hK _ _).2 (by rw [inv_mul_cancel_left]; exact h.property)).symm.trans (hsec q hq)

/-- The fiber coordinate of {forward}`localSectionTrivializationOfCosetFibers`: over {lean}`U` it is
$`s(\pi(g))^{-1} \cdot g`, and elsewhere it is $`1`. -/
@[to_additive /-- The fiber coordinate of {forward}`localSectionTrivializationOfCosetFibers`: over
{lean}`U` it is {lean}`-s (π g) + g`, and elsewhere it is $`0`. -/]
private def localSectionFiber (hK : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ K) (U : Set X) (s : X → G)
    (hsec : ∀ q ∈ U, π (s q) = q) (g : G) : K :=
  letI := Classical.dec (π g ∈ U)
  if hg : π g ∈ U then ⟨(s (π g))⁻¹ * g, (hK _ _).1 (hsec _ hg)⟩ else 1

@[to_additive]
private theorem coe_localSectionFiber {hK : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ K}
    {hsec : ∀ q ∈ U, π (s q) = q} {g : G} (hg : π g ∈ U) :
    (localSectionFiber hK U s hsec g : G) = (s (π g))⁻¹ * g := by
  simp only [localSectionFiber, hg, ↓reduceDIte]

variable [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G] [TopologicalSpace X]

/-- Let $`\pi : G \to X` be a continuous map whose fibres are the left cosets of a subgroup
{lean}`K`. A section {lean}`s` of {lean}`π`, continuous on an open set {lean}`U`, defines the local
product chart of {lean}`π` over {lean}`U` with fibre {lean}`K`: it sends $`g` over {lean}`U` to
$`(\pi(g), s(\pi(g))^{-1} \cdot g)`, and its inverse sends $`(q, h)` to $`s(q) \cdot h`. -/
@[to_additive /-- Let $`\pi : G \to X` be a continuous map whose fibres are the cosets of an
additive subgroup {lean}`K`. A section {lean}`s` of {lean}`π`, continuous on an open set {lean}`U`,
defines the local product chart of {lean}`π` over {lean}`U` with fibre {lean}`K`: it sends $`g` over
{lean}`U` to $`(\pi(g), -s(\pi(g)) + g)`, and its inverse sends $`(q, h)` to $`s(q) + h`. -/]
def localSectionTrivializationOfCosetFibers (K : Subgroup G) (hπ : Continuous π)
    (hK : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ K) (U : Set X) (hU : IsOpen U) (s : X → G)
    (hs : ContinuousOn s U) (hsec : ∀ q ∈ U, π (s q) = q) : Bundle.Trivialization K π where
  toFun g := (π g, localSectionFiber hK U s hsec g)
  invFun p := s p.1 * p.2
  source := π ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hg := ⟨hg, mem_univ _⟩
  map_target' p hp := by
    rw [mem_preimage, map_mul_eq_of_localSection hK hsec hp.1]
    exact hp.1
  left_inv' g hg := by
    simp only [coe_localSectionFiber hg, mul_inv_cancel_left]
  right_inv' p hp := by
    have hp' := map_mul_eq_of_localSection hK hsec hp.1 p.2
    refine Prod.ext hp' (Subtype.ext ?_)
    rw [coe_localSectionFiber (hp'.symm ▸ hp.1 : π (s p.1 * p.2) ∈ U), hp', inv_mul_cancel_left]
  open_source := hU.preimage hπ
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    refine hπ.continuousOn.prodMk ?_
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ((hs.comp hπ.continuousOn fun _ hg ↦ hg).inv.mul continuousOn_id).congr
      fun g hg ↦ coe_localSectionFiber hg
  continuousOn_invFun :=
    (hs.comp (continuousOn_fst (s := U ×ˢ univ)) fun _ hp ↦ hp.1).mul
      (continuous_subtypeVal.comp_continuousOn continuousOn_snd)
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {hπ : Continuous π} {hK : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ K} {hU : IsOpen U}
  {hs : ContinuousOn s U} {hsec : ∀ q ∈ U, π (s q) = q}

/-- The base of {name}`localSectionTrivializationOfCosetFibers` is the domain of the local section.
-/
@[to_additive (attr := simp)]
theorem localSectionTrivializationOfCosetFibers_baseSet :
    (localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec).baseSet = U := (rfl)

/-- On the chart source, the fiber coordinate of {name}`localSectionTrivializationOfCosetFibers` is
$`s(\pi(g))^{-1} \cdot g`. -/
@[to_additive (attr := simp) /-- On the chart source, the fiber coordinate of
{name}`localSectionTrivializationOfCosetFibers` is {lean}`-s (π g) + g`. -/]
theorem localSectionTrivializationOfCosetFibers_fiberCoordinate {g : G} (hg : π g ∈ U) :
    ((localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec g).2 : G) = (s (π g))⁻¹ * g :=
  coe_localSectionFiber (hK := hK) (hsec := hsec) hg

/-- The inverse of {name}`localSectionTrivializationOfCosetFibers` reconstructs a group element by
multiplying the section by the fiber. -/
@[to_additive (attr := simp) /-- The inverse of {name}`localSectionTrivializationOfCosetFibers`
reconstructs a group element by adding the fiber to the section. -/]
theorem localSectionTrivializationOfCosetFibers_symm_apply (p : X × K) :
    (localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec).toOpenPartialHomeomorph.symm
      p = s p.1 * p.2 := (rfl)

/-- {name}`localSectionTrivializationOfCosetFibers` intertwines right multiplication by {lean}`K` on
{lean}`G` with right multiplication on the fibre. -/
@[to_additive /-- {name}`localSectionTrivializationOfCosetFibers` intertwines addition of elements
of {lean}`K` on {lean}`G` with addition on the fibre. -/]
theorem localSectionTrivializationOfCosetFibers_apply_mul {g : G} (hg : π g ∈ U) (h : K) :
    localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec (g * h) =
      ((localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec g).1,
        (localSectionTrivializationOfCosetFibers K hπ hK U hU s hs hsec g).2 * h) := by
  have hgh : π (g * h) = π g :=
    ((hK _ _).2 (by rw [inv_mul_cancel_left]; exact h.property)).symm
  refine Prod.ext hgh (Subtype.ext ?_)
  rw [Subgroup.coe_mul, localSectionTrivializationOfCosetFibers_fiberCoordinate (hgh.symm ▸ hg),
    localSectionTrivializationOfCosetFibers_fiberCoordinate hg, hgh, mul_assoc]

end Projection

section LocalSection

variable [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G] (H : Subgroup G)

/-- A continuous local section of a subgroup quotient defines the standard local product chart.

On the source {lean}`(QuotientGroup.mk : G → G ⧸ H) ⁻¹' U`, the chart sends $`g` to
$`([g], s([g])^{-1} \cdot g)`. Its inverse sends $`(q, h)` to $`s(q) \cdot h`.
-/
@[to_additive
  /-- A continuous local section of an additive-subgroup quotient defines the standard local
  product chart. On the source `mk ⁻¹' U`, the chart sends `g` to `([g], -s([g]) + g)`. Its
  inverse sends `(q, h)` to `s(q) + h`. -/]
def localSectionTrivialization (U : Set (G ⧸ H)) (hU : IsOpen U) (s : G ⧸ H → G)
    (hs : ContinuousOn s U) (hsec : ∀ q ∈ U, (s q : G ⧸ H) = q) :
    Bundle.Trivialization H (QuotientGroup.mk : G → G ⧸ H) :=
  H.localSectionTrivializationOfCosetFibers QuotientGroup.continuous_mk
    (fun _ _ ↦ QuotientGroup.eq) U hU s hs hsec

variable {H} {U : Set (G ⧸ H)} {s : G ⧸ H → G} {hU : IsOpen U} {hs : ContinuousOn s U}
  {hsec : ∀ q ∈ U, (s q : G ⧸ H) = q}

/-- The base of the quotient trivialization is the domain of the local section. -/
@[to_additive (attr := simp)]
theorem localSectionTrivialization_baseSet :
    (localSectionTrivialization H U hU s hs hsec).baseSet = U := (rfl)

/-- On the chart source, the fiber coordinate is $`s([g])^{-1} \cdot g`. -/
@[to_additive (attr := simp)
  /-- On the chart source, the fiber coordinate is `-s([g]) + g`. -/]
theorem localSectionTrivialization_fiberCoordinate {g : G} (hg : (g : G ⧸ H) ∈ U) :
    ((localSectionTrivialization H U hU s hs hsec g).2 : G) = (s g)⁻¹ * g :=
  localSectionTrivializationOfCosetFibers_fiberCoordinate hg

/-- The inverse chart reconstructs a group element by multiplying the section by the fiber. -/
@[to_additive (attr := simp)
  /-- The inverse chart reconstructs a group element by adding the fiber to the section. -/]
theorem localSectionTrivialization_symm_apply (p : (G ⧸ H) × H) :
    (localSectionTrivialization H U hU s hs hsec).toOpenPartialHomeomorph.symm p =
      s p.1 * p.2 := (rfl)

end LocalSection

end

end Subgroup
