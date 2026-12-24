/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Pullback
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import scripts.DocRoles

set_option doc.verso true

/-!
# Every graphon is pulled back from a standard Borel carrier

A graphon is jointly measurable, so it depends on only countably many measurable sets of each
argument: it factors as $`W(x, y) = V(q(x), q(y))` through a measurable
$`q : \Omega \to \mathbb{N} \to \operatorname{Bool}` into the Cantor space, and the factor $`V` is
again symmetric and $`[0, 1]`-valued
({forward}`TauCeti.DenseGraphLimits.Graphon.exists_comap_natBool`). Since $`q` is measure preserving
onto the pushforward $`q_* \mu`, this presents an arbitrary graphon as a pullback
$`W = \operatorname{comap}(V, q)` of a graphon on a *standard Borel* probability carrier.

This is the carrier-free half of Janson's Lemma 7.3, and it is what removes the standard Borel
hypothesis from the arguments that need one: the measure-theoretic input has no hypothesis on
$`\Omega` at all, because the factorization happens before any measure is involved.

Symmetry and the range constraint are _retained_, not re-imposed: the factor produced by the
measurable factorization need be neither, so it is averaged with its transpose and truncated to
$`[0, 1]`. Both operations are invisible on the image of $`q`, where the values are already
symmetric and in $`[0, 1]`.

## Main results

* {forward}`TauCeti.DenseGraphLimits.Graphon.exists_comap_natBool` — every graphon is the pullback,
  along a measurable map to the Cantor space, of a graphon on the pushforward measure.

## References

* S. Janson, _Graphons, cut norm and distance, couplings and rearrangements_, NYJM Monographs 4
  (2013), Lemma 7.3.
-/

public section

open MeasureTheory

namespace TauCeti

namespace DenseGraphLimits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- *Every graphon is a pullback from a standard Borel carrier* (Janson, Lemma 7.3). There is a
measurable $`q : \Omega \to \mathbb{N} \to \operatorname{Bool}` and a graphon $`V` on the Cantor
space, carrying the pushforward measure $`q_* \mu`, with $`W` equal to
{name}`TauCeti.DenseGraphLimits.Graphon.comap` of $`V` along $`q`; no hypothesis on {lean}`Ω` is
needed.

The map $`q` is measure preserving from {lean}`μ` onto $`q_* \mu` by construction, so {lean}`W` and
$`V` have the same observables; this is the reduction that lets a statement proved over standard
Borel carriers be transported to an arbitrary probability carrier. -/
theorem Graphon.exists_comap_natBool (W : Graphon Ω μ) :
    ∃ (q : Ω → ℕ → Bool) (hq : Measurable q) (V : Graphon (ℕ → Bool) (μ.map q)),
      V.comap q hq μ = W := by
  obtain ⟨q, g, hq, hg, hW⟩ :=
    W.measurable.exists_eq_measurable_comp_prodMap_self
  have hgq : ∀ x y : Ω, g (q x, q y) = W x y := fun x y => (congrFun hW (x, y)).symm
  let V : Graphon (ℕ → Bool) (μ.map q) := Graphon.clampSymm (μ.map q) (fun a b => g (a, b)) hg
  have hVq : ∀ x y, V (q x) (q y) = W x y := by
    intro x y
    dsimp only [V]
    calc
      _ = g (q x, q y) := Graphon.clampSymm_apply_of_symm_of_mem (μ.map q)
        (fun a b => g (a, b)) hg (x := q x) (y := q y)
        (by rw [hgq, hgq, W.symm]) (by rw [hgq]; exact W.mem_Icc x y)
      _ = W x y := hgq x y
  exact ⟨q, hq, V, Graphon.ext fun x y => by simp only [Graphon.comap_apply]; exact hVq x y⟩

end DenseGraphLimits

end TauCeti
