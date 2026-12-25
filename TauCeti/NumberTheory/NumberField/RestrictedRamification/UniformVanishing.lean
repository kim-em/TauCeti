/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.UniformVanishing
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform vanishing of cocycles of bounded exponent on $`G_{K,S}`

Let $`K` be a number field, $`\Omega` a normal extension of $`K`, such as a separable closure, and
$`S` a finite set of finite places of $`K`. For an open subgroup $`U` of $`G_{K,S}` and $`m \ne 0`
there is one open normal subgroup $`N \le U` of $`G_{K,S}` such that, for every discrete
$`G_{K,S}`-module $`B` killed by $`m` on which $`U` acts trivially, every continuous $`1`-cocycle
$`G_{K,S} \to B` vanishes on $`N`, and is therefore constant on the cosets of $`N`
({forward}`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1`).

The finiteness input is Hermite's theorem in the form
{name}`TauCeti.RestrictedRamification.finite_continuousMonoidHom`: the open subgroup $`U` has only
finitely many continuous homomorphisms to $`\mathbb{Z}/m`. The uniformity argument is the abstract
one of {name}`TauCeti.ContCohomology.exists_openNormalSubgroup_forall_mem_Z1`.

This is the step that lets one count cocycles of $`G_{K,S}` with values in all modules killed by
$`m` at once, as functions on one finite quotient $`G_{K,S} / N`.

## Main results

* {forward}`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1`: one open normal
  subgroup $`N \le U` on which every continuous $`1`-cocycle with values in a discrete module killed
  by $`m` and fixed by $`U` vanishes.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/New/Congruences/Selmer/OneSystem.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/New/Congruences/Selmer/OneSystem.lean),
declaration the source's auxiliary lemma, which works on $`\operatorname{Gal}(\Omega/E)` with
cocycles unramified outside $`S` and takes its finiteness input from ideles; here the group is
$`G_{K,S}` and the input is Hermite's theorem.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, §4, Lemma 4.9.
-/

public section

open IsDedekindDomain

open scoped NumberField

namespace TauCeti.RestrictedRamification

universe u v

variable {K : Type*} {Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- *Uniform vanishing of cocycles of bounded exponent on $`G_{K,S}`.* For an open subgroup
{lean}`U` of $`G_{K,S}` and $`m \ne 0`, there is one open normal subgroup $`N \le U` of $`G_{K,S}`
such that, for every discrete $`G_{K,S}`-module $`B` killed by {lean}`m` on which {lean}`U` acts
trivially, every continuous $`1`-cocycle $`f : G_{K,S} \to B` vanishes on $`N` and satisfies
$`f(g \cdot n) = f(g)` for $`n \in N`. -/
theorem exists_openNormalSubgroup_forall_mem_Z1 (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) (U : OpenSubgroup (galoisGroupS K Ω S)) (m : ℕ) [NeZero m] :
    ∃ N : OpenNormalSubgroup (galoisGroupS K Ω S), N.toSubgroup ≤ U ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
        [DistribMulAction (galoisGroupS K Ω S) B], (∀ b : B, m • b = 0) →
          (∀ u ∈ U, ∀ b : B, u • b = b) →
          ∀ f ∈ ContCohomology.Z1 (galoisGroupS K Ω S) B, ∀ n ∈ N, f n = 0 ∧ ∀ g, f (g * n) = f g :=
  have := finite_continuousMonoidHom S hS U.isOpen (Multiplicative (ZMod m))
  have : Finite (continuousZModDual m U) := inferInstanceAs (Finite (Additive _))
  ContCohomology.exists_openNormalSubgroup_forall_mem_Z1 (U := U.toSubgroup) U.isOpen m

end TauCeti.RestrictedRamification
