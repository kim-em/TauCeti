/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Trace and determinant of a rank-two representation

Let $`\rho` be a representation of a group $`\Gamma` on a free module of rank two over a commutative
ring $`A`, with trace $`T(g) = \operatorname{tr}(\rho(g))` and determinant
$`\delta(g) = \det(\rho(g))`. Then

$`\delta(g) \cdot T(g^{-1}(h)) - T(g) \cdot T(h) + T(g(h)) = 0`,

the trace of the Cayley–Hamilton identity of $`\rho g` multiplied by $`\rho(g^{-1} h)`. Together
with the multiplicativity of $`\delta` (the determinant character
{name (scope := "TauCeti.RepresentationTheory.Charpoly")}`Representation.detChar`), $`T(1) = 2`
({name}`LinearMap.trace_one`) and $`T(g h) = T(h g)` ({name}`LinearMap.trace_mul_comm`), these are
the identities that make $`(T, \delta)` a two-dimensional determinant on $`\Gamma`.

Taking $`h = 1` gives $`\delta(g) \cdot T(g^{-1}) = T(g)` for the character $`T`. In particular a
rank-two representation whose action has determinant one has a character invariant under inversion,
that is, the same character as its dual. This is the character form of the self-duality of the
standard representation of $`\operatorname{SL}_2` given by the determinant pairing; it makes the
McKay matrix of such a representation symmetric.

## Main results

* {forward}`Representation.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two`:
  $`\delta(g) \cdot T(g^{-1}(h)) - T(g) \cdot T(h) + T(g(h)) = 0`.
* {forward}`Representation.det_mul_character_inv_of_finrank_eq_two`:
  $`\delta(g) \cdot \chi(g^{-1}) = \chi(g)`.
* {forward}`Representation.character_inv_of_finrank_eq_two`: $`\chi(g^{-1}) = \chi(g)` when
  $`\delta g = 1`.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, Lemma 1.9, p. 11.
-/

public section

open Module

namespace Representation

variable {A Γ M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Group Γ] [Nontrivial A] [Module.Free A M] [Module.Finite A M]

/-- *The rank-two trace identity.* For a representation {lean}`ρ` of a group on a free module of
rank two,
$`\det(\rho(g)) \cdot tr(\rho(g^{-1}(h))) - tr(\rho(g)) \cdot tr(\rho(h)) + tr(\rho(g(h))) = 0`. -/
theorem det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two
    (ρ : Representation A Γ M) (hM : finrank A M = 2) (g h : Γ) :
    LinearMap.det (ρ g) * LinearMap.trace A M (ρ (g⁻¹ * h)) -
        LinearMap.trace A M (ρ g) * LinearMap.trace A M (ρ h) +
      LinearMap.trace A M (ρ (g * h)) = 0 := by
  rw [ρ.map_mul, ρ.map_mul]
  exact LinearMap.det_mul_trace_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two hM
    (by rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]) (ρ h)

end Representation

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] [Module.Free k V]

/-- *The character of a two-dimensional representation at an inverse*: for every group element
{lean}`g`, $`\det(\rho(g)) \cdot \chi(g^{-1}) = \chi(g)`. This is the rank-two trace identity at
$`h = 1`. -/
theorem det_mul_character_inv_of_finrank_eq_two (ρ : Representation k G V)
    (hV : finrank k V = 2) (g : G) :
    LinearMap.det (ρ g) * ρ.character g⁻¹ = ρ.character g := by
  have : Nontrivial k := by
    by_contra hk
    have := not_nontrivial_iff_subsingleton.mp hk
    have : Subsingleton V := Module.subsingleton k V
    simp at hV
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have h := ρ.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two hV g 1
  simp only [mul_one, map_one, LinearMap.trace_one, hV] at h
  simp only [character]
  linear_combination h

/-- *Two-dimensional representations of determinant one have characters invariant under
inversion*: if {lean}`ρ g` has determinant one, then $`\chi(g^{-1}) = \chi(g)`. -/
theorem character_inv_of_finrank_eq_two (ρ : Representation k G V) (hV : finrank k V = 2)
    {g : G} (hg : LinearMap.det (ρ g) = 1) : ρ.character g⁻¹ = ρ.character g := by
  simpa [hg] using ρ.det_mul_character_inv_of_finrank_eq_two hV g

end Representation
