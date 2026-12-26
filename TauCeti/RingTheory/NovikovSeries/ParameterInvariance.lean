/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.NovikovSeries.Topology
import TauCeti.Algebra.Ring.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance up to sign of Novikov series over a connected parameter space

Let $`X` be a preconnected space of parameters, $`S \subseteq X` a dense set of regular parameters,
and $`f : X \to \prod_i \operatorname{Nov}(K_i, H, N)` a quantity defined at the regular parameters
with values in a product of Novikov rings with the period topology, such as the torsion of a
Floer–Novikov complex times its zeta function, read in the Novikov field components of its total
ring of fractions
({name (scope := "TauCeti.RingTheory.NovikovSeries.PeriodKernel")}`TauCeti.NovikovSeries.splitFractionReduction`).
Suppose that near every parameter the regular parameters fall into finitely many pieces along each
of which $`f` converges, and that any two of these limits differ by a factor $`\varepsilon` with
$`\varepsilon \cdot \varepsilon = 1`. At a regular parameter there is a single piece, and
convergence is the cutoff continuity of the torsion
({name (scope := "TauCeti.RingTheory.NovikovSeries.CutoffContinuity")}`TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseParityTorsion`);
at an event the pieces are the two sides, and the factor is the sign of the event identity, as at
the death of a pair of generators
({name (scope := "TauCeti.RingTheory.NovikovSeries.ParityComplex.Death")}`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`).
Then $`f` takes the same value at any two regular parameters, up to such a factor
({forward}`TauCeti.NovikovSeries.exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin`).

The events may accumulate, as they do in a generic family of Floer–Novikov complexes, where finitely
many occur below each period cutoff. The argument is therefore not an induction over the events.
Below each cutoff, agreement up to sign spreads along the connected parameter space
({name}`TauCeti.eq_or_eq_neg_of_forall_exists_mem_nhds`), and a series whose coefficients vanish
below every cutoff is $`0`. Nothing about completeness of the coefficients or of a total ring of
fractions is used.

When the components are domains, a factor $`\varepsilon` with $`\varepsilon \cdot \varepsilon = 1`
is a sign in each component, which may differ from one component to another
({name}`Pi.exists_mul_self_eq_one_and_eq_mul_iff`); the factor relating the values at two regular
parameters is of the same kind. Each component is treated separately by
{name}`TauCeti.IsEnergyFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin`, for the period filtration
({name}`TauCeti.NovikovSeries.isEnergyFiltration_periodFiltration`).

## Main results

* {forward}`TauCeti.NovikovSeries.exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin`: a family
  of Novikov series whose limits near every parameter agree up to a factor squaring to $`1` takes
  values at any two regular parameters that agree up to such a factor.

## References

* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  209–244, §3 (invariance of the torsion times the zeta function below each period cutoff).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
-/

public section

open Filter Topology

namespace TauCeti

namespace NovikovSeries

variable {ι : Type*} {K : ι → Type*} [∀ i, Ring (K i)] {H : Type*} [AddMonoid H] {N : H →+ ℝ}
  [∀ i, NoZeroDivisors (NovikovSeries (K i) H N)] {X : Type*} [TopologicalSpace X]

/-- *Invariance up to a square root of $`1` over a connected parameter space.* Let {lean}`S` be
dense in a preconnected space {lean}`X` and $`f : X \to \prod_i \operatorname{Nov}(K_i, H, N)`, each
component a domain. Suppose that near every parameter the points of {lean}`S` lie in finitely many
pieces $`P(j)`, along each of which {lean}`f` tends to a limit $`v(j)` in the period topology, and
that any two limits satisfy $`v(j) = \varepsilon \cdot v(k)` for some $`\varepsilon` with
$`\varepsilon \cdot \varepsilon = 1`. Then $`f(b) = \varepsilon \cdot f(a)` for some $`\varepsilon`
with $`\varepsilon \cdot \varepsilon = 1`, for all $`a, b \in S`. -/
theorem exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin [PreconnectedSpace X]
    {S : Set X} (hS : Dense S) {f : X → ∀ i, NovikovSeries (K i) H N}
    (h : ∀ x, ∃ (n : ℕ) (P : Fin n → Set X) (v : Fin n → ∀ i, NovikovSeries (K i) H N),
      (∀ᶠ y in 𝓝 x, y ∈ S → ∃ j, y ∈ P j) ∧ (∀ j, Tendsto f (𝓝[P j] x) (𝓝 (v j))) ∧
        ∀ j k, ∃ ε, ε * ε = 1 ∧ v j = ε * v k)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : ∃ ε, ε * ε = 1 ∧ f b = ε * f a := by
  -- Componentwise, a square root of `1` in a domain is `±1`, so the limits agree up to sign and
  -- the values at `a` and `b` agree up to sign.
  refine Pi.exists_mul_self_eq_one_and_eq_mul_iff.2 fun i ↦ ?_
  refine isEnergyFiltration_periodFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin hS
    (f := fun x ↦ f x i) (fun x ↦ ?_) ha hb
  obtain ⟨n, P, v, hP, hv, hsign⟩ := h x
  exact ⟨n, P, fun j ↦ v j i, hP, fun j ↦ tendsto_pi_nhds.1 (hv j) i,
    fun j k ↦ Pi.exists_mul_self_eq_one_and_eq_mul_iff.1 (hsign j k) i⟩

end NovikovSeries

end TauCeti
