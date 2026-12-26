/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Interaction between exponents and $`U`-operators

Let $`\rho` be a smooth representation of a topological group $`G` (with separately continuous
multiplication) on a module $`V` over a commutative ring $`A`, let $`C` be a compact subgroup of
$`G` whose pro-order is invertible in $`A`, and let $`e_C`, the operator
{name}`Representation.smoothAverage` of the restriction of $`\rho` to $`C` (using the invertibility
hypothesis $`hC`) be the averaging projector onto $`V^C`.

This file records the interaction between exponents ({name}`Representation.IsExponent`) and the
$`U`-operators ({name}`Representation.uOperator`, {name}`Representation.invariantsUOperator`):

* Any exponent $`\mathcal{l}` for $`(T, \xi)` is a $`\xi`-eigenfunctional for $`U_t` on $`V^C` (and
  after $`e_C` on all of $`V`).
* *Kernel-shifted exponents*: if an $`A`-linear map $`S : V \to W'` satisfies the exponent identity
  for a monoid homomorphism $`\eta : T \to A` on $`\ker \mathcal{l}` (which implies
  $`S(e_C(v)) = S(v)` via {name}`Representation.IsExponent.map_smoothAverage_of_ker`), and
  $`w \in T` satisfies $`U_w \circ U_t = U_t \circ U_w` on $`V^C` for all $`t \in T`, then
  $`S \circ (\rho w \circ e_C - \xi w \cdot id)` is an exponent for $`(T, \eta)`. This is the step
  used when exchanging adjacent roots of an exponent via an intertwining operator on the kernel of
  $`\mathcal{l}`.

## Main results

* {forward}`Representation.IsExponent.map_uOperator_smoothAverage`:
  $`\mathcal{l}(U_t(e_C(v))) = \xi(t) \cdot \mathcal{l}(v)` for all $`t : T` and $`v : V`.
* {forward}`Representation.IsExponent.map_uOperator_apply`:
  $`\mathcal{l}(U_t(v)) = \xi(t) \cdot \mathcal{l}(v)` for all $`t : T` and $`v \in V^C`.
* {forward}`Representation.IsExponent.map_invariantsUOperator`:
  $`\mathcal{l}(\operatorname{invariantsUOperator}(t, v)) = \xi(t) \cdot \mathcal{l}(v)` for all
  $`t : T` and $`v : V^C`.
* {forward}`Representation.IsExponent.comp_sub_smul`: $`S \circ (\rho w \circ e_C - \xi w \cdot id)`
  is an exponent for $`\eta` whenever $`S` satisfies the $`\eta`-exponent identity on
  $`\ker \mathcal{l}` and $`U_w` commutes with $`U_t` on $`V^C` for all $`t : T`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
(the kernel-shifted exponent construction in the source's lemma on sorted exponents
(New.IsExponent.exists\_sorted) and the $`U`-operator eigenfunctional step in the source's lemma on
sorted Iwahori eigenvectors for diagonal elements of GL
(New.exists\_sorted\_isIwahoriEigen\_of\_diagGL\_smul)), generalised from pro-$`p` Iwahori exponents
of $`\operatorname{GL}_N(F)` to an arbitrary compact subgroup $`C` of invertible pro-order and
submonoid $`T`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Representation

variable {A G V W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ξ η : T →* A} {ℓ : V →ₗ[A] W}

/-- An exponent {lean}`ℓ` for $`(T, \xi)` satisfies
$`\mathcal{l}(U_t(e_C(v))) = \xi(t) \cdot \mathcal{l}(v)` for every $`t \in T` and $`v \in V`. -/
theorem IsExponent.map_uOperator_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) (v : V) :
    ℓ (ρ.uOperator C hC t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v := by
  rw [uOperator_apply, hℓ.map_smoothAverage, hℓ.apply]

/-- On {lean}`C`-invariant vectors $`v \in V^C`, an exponent {lean}`ℓ` for $`(T, \xi)` is a
{lean}`ξ`-eigenfunctional for the $`U`-operators:
$`\mathcal{l}(U_t(v)) = \xi(t) \cdot \mathcal{l}(v)` for every $`t \in T`. -/
theorem IsExponent.map_uOperator_apply (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ℓ (ρ.uOperator C hC t v) = ξ t • ℓ v := by
  have h := hℓ.map_uOperator_smoothAverage t v
  rwa [smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hv] at h

/-- On $`V^C`, an exponent {lean}`ℓ` for $`(T, \xi)` satisfies
$`\mathcal{l}(\operatorname{invariantsUOperator}(t, v)) = \xi(t) \cdot \mathcal{l}(v)` for every
$`t \in T` and $`v : V^C`. -/
theorem IsExponent.map_invariantsUOperator (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T)
    (v : invariants (ρ.comp C.subtype)) :
    ℓ (ρ.invariantsUOperator C hC t v) = ξ t • ℓ v := by
  rw [coe_invariantsUOperator_apply, hℓ.map_uOperator_apply t v.property]

/-- *Kernel-shifted exponent.* Let {lean}`ℓ : V →ₗ[A] W` be an exponent for $`(T, \xi)` and let
{lean}`S : V →ₗ[A] W'` satisfy the exponent identity for {lean}`η : T →* A` on $`\ker \mathcal{l}`.
If $`w \in T` is such that $`U_w` commutes with $`U_t` on $`V^C` for every $`t \in T`, then
$`S \circ (\rho w \circ e_C - \xi w \cdot id)` is an exponent for $`(T, \eta)`. -/
theorem IsExponent.comp_sub_smul (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v)) :
    IsExponent ρ C hC T η
      (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id)) := by
  rw [isExponent_iff]
  intro t v
  set eC := smoothAverage (ρ.comp C.subtype) hC
  let L : V →ₗ[A] V := ρ w ∘ₗ eC - ξ w • LinearMap.id
  have hSC : ∀ u : V, S (eC u) = S u :=
    hℓ.map_smoothAverage_of_ker fun z hz ↦ by simpa using hS 1 z hz
  have hv : eC v ∈ invariants (ρ.comp C.subtype) :=
    smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC v
  have hker : ℓ (L v) = 0 := by
    simp [L, eC, hℓ.apply]
  have hswap : S (ρ w (eC (ρ t (eC v)))) = S (ρ t (eC (ρ w (eC v)))) := by
    calc
      S (ρ w (eC (ρ t (eC v))))
          = S (eC (ρ w (eC (ρ t (eC v))))) := (hSC _).symm
      _ = S (ρ.uOperator C hC w (ρ.uOperator C hC t (eC v))) := by
            rw [uOperator_apply, uOperator_apply]
      _ = S (ρ.uOperator C hC t (ρ.uOperator C hC w (eC v))) := by
            rw [hcomm t _ hv]
      _ = S (eC (ρ t (eC (ρ w (eC v))))) := by
            rw [uOperator_apply, uOperator_apply]
      _ = S (ρ t (eC (ρ w (eC v)))) := hSC _
  calc
    (S ∘ₗ L) (ρ t (eC v))
        = S (ρ w (eC (ρ t (eC v)))) - ξ w • S (ρ t (eC v)) := by
          simp [L]
    _ = S (ρ t (eC (L v))) := by
          rw [hswap]
          simp [L]
    _ = η t • (S ∘ₗ L) v :=
          hS t _ hker

end Representation
