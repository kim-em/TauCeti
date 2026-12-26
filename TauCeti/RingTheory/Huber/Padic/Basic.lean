/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Ring.Compact
public import TauCeti.RingTheory.AdicRing.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.Ring.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# The p-adic integers are an adic ring, a Huber ring, and not a Tate ring

$`\mathbb{Z}_p` with its norm topology is an adic ring of finite ideal type and hence a Huber ring,
with $`(\mathbb{Z}_p, (p))` as a pair of definition, and it is not a Tate ring. After the discrete
case it is the simplest example, and it separates {name}`TauCeti.Huber.IsHuberRing` from
{name}`TauCeti.Huber.IsTateRing`: the topology is adic for the proper ideal $`(p)`, so no unit is
topologically nilpotent.

## Main results

* {forward}`TauCeti.Huber.PadicInt.coe_maximalIdeal_pow`: $`(p)^n` is the closed ball of radius
  $`p^{-n}`. Openness is Mathlib's {name}`IsLocalRing.isOpen_maximalIdeal_pow`.
* {forward}`TauCeti.Huber.PadicInt.isAdic_maximalIdeal`: the norm topology of $`\mathbb{Z}_p` is the
  $`(p)`-adic topology, the case of the compact noetherian local ring $`\mathbb{Z}_p` of
  {name}`IsLocalRing.isAdic_maximalIdeal`; this comparison of topologies is what a pair of
  definition requires.
* {forward}`PadicInt.continuous_of_isAdic`: consequently a ring homomorphism out of $`\mathbb{Z}_p`
  is continuous for every $`J`-adic topology on the target with $`p \in J`.
* {forward}`TauCeti.Huber.PadicInt.instIsLinearTopology`: consequently $`\mathbb{Z}_p` is linearly
  topologized, and {forward}`TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd`: its
  topologically nilpotent elements are the multiples of $`p`.
* {forward}`TauCeti.Huber.PadicInt.isAdicRing`, {forward}`TauCeti.Huber.PadicInt.isHuberRing`, and
  {forward}`TauCeti.Huber.PadicInt.not_isTateRing`: $`\mathbb{Z}_p` is an adic ring of finite ideal
  type (hence a Huber ring) and not a Tate ring.

## Implementation notes

The pair of definition $`(\mathbb{Z}_p, (p))` is the general adic pair
{name}`TauCeti.Huber.PairOfDefinition.adic` of {module}`TauCeti.RingTheory.Huber.Adic`, applied to
the maximal ideal.

## Scope

Only $`\mathbb{Z}_p` is treated here. That $`\mathbb{Q}_p` is a Tate ring is in
{module -checked}`TauCeti.RingTheory.Huber.Padic.Field`, and that the Tate algebra
$`\mathbb{Q}_p\langle T_1,\ldots,T_n\rangle` is a complete strongly noetherian Tate ring is in
{module -checked}`TauCeti.RingTheory.Huber.Padic.TateAlgebra`.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], §6, where Huber and Tate rings are introduced
  (Proposition and Definition 6.1) and $`\mathbb{Z}_p` is the standard example of a Huber ring that
  is not Tate.
-/

public section

open Topology IsLocalRing

namespace TauCeti.Huber

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- The {lean}`n`-th power of the maximal ideal of $`\mathbb{Z}_p` is the closed ball of radius
$`p^{-n}`: this is what ties the norm topology to the $`(p)`-adic one. -/
theorem coe_maximalIdeal_pow (n : ℕ) :
    ((maximalIdeal ℤ_[p] ^ n : Ideal ℤ_[p]) : Set ℤ_[p])
      = {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ)} := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    ← _root_.PadicInt.norm_le_pow_iff_mem_span_pow]

/-- *The norm topology of $`\mathbb{Z}_p` is the $`(p)`-adic topology.* -/
theorem isAdic_maximalIdeal : IsAdic (maximalIdeal ℤ_[p]) :=
  IsLocalRing.isAdic_maximalIdeal ℤ_[p]

/-- *Ring homomorphisms out of $`\mathbb{Z}_p` are continuous for adic topologies containing
{lean}`p`*: the topology of $`\mathbb{Z}_p` is the $`(p)`-adic one, and {lean}`f` maps $`(p)` into
{lean}`J`. -/
theorem _root_.PadicInt.continuous_of_isAdic {A : Type*} [CommRing A] [TopologicalSpace A]
    {J : Ideal A} (hJ : IsAdic J) (hp : (p : A) ∈ J) (f : ℤ_[p] →+* A) : Continuous f :=
  isAdic_maximalIdeal.continuous_of_map_le_radical hJ (IsNoetherian.noetherian _) <| by
    rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.le_radical hp

/-- The norm topology of $`\mathbb{Z}_p` is linear: the ideals $`(p^n)` are a neighbourhood basis of
zero. -/
instance instIsLinearTopology : IsLinearTopology ℤ_[p] ℤ_[p] :=
  isAdic_maximalIdeal.isLinearTopology

/-- A {lean}`p`-adic integer is topologically nilpotent exactly when it is divisible by {lean}`p`.
-/
theorem isTopologicallyNilpotent_iff_dvd {c : ℤ_[p]} :
    IsTopologicallyNilpotent c ↔ (p : ℤ_[p]) ∣ c := by
  rw [isAdic_maximalIdeal.isTopologicallyNilpotent_iff_mem_radical,
    (maximalIdeal.isMaximal ℤ_[p]).isPrime.radical, _root_.PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- *$`\mathbb{Z}_p` is an adic ring of finite ideal type*, with $`(p)` as a finitely generated
ideal of definition. -/
instance isAdicRing : IsAdicRing ℤ_[p] :=
  ⟨maximalIdeal ℤ_[p], IsNoetherian.noetherian _, isAdic_maximalIdeal, inferInstance⟩

/-- *$`\mathbb{Z}_p` is a Huber ring*, with $`(\mathbb{Z}_p, (p))` as a pair of definition: the norm
topology is the adic topology of the principal ideal $`(p)`. -/
instance isHuberRing : IsHuberRing ℤ_[p] := inferInstance

/-- *$`\mathbb{Z}_p` is not a Tate ring*: it admits no pseudouniformiser. Together with
{name}`TauCeti.Huber.PadicInt.isHuberRing` this separates {name}`IsHuberRing` from
{name}`IsTateRing`. -/
theorem not_isTateRing : ¬ IsTateRing ℤ_[p] := fun _ ↦
  (maximalIdeal.isMaximal ℤ_[p]).ne_top (IsTateRing.eq_top_of_isAdic isAdic_maximalIdeal)

end PadicInt

end TauCeti.Huber
