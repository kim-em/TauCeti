/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Multilinear.Quotient
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideal congruences for alternating maps

This file establishes determinant-scaling congruence theorems modulo an ideal $`I \subseteq R` for
alternating maps over a commutative ring $`R`.

## Main results

* {forward}`AlternatingMap.sub_det_smul_mem_smul_span_range` and
  {forward}`AlternatingMap.sub_smul_mem_smul_span_range_of_det_sub_mem`: if
  $`f \equiv N(g, \operatorname{mod}(I) \cdot \top)` and $`\det N \equiv c \pmod{I}`, then
  $`\omega(f) - c \cdot \omega(g) \in I \cdot \operatorname{span}_R(\operatorname{range}(\omega))`.
* {forward}`AlternatingMap.map_apply_eq_map_smul_of_sub_mem`: under the same congruences, any
  additive map $`\varphi` annihilating $`r \cdot \omega m` for $`r \in I` satisfies
  $`\varphi(\omega(f)) = \varphi(c \cdot \omega(g))`.
* {forward}`AlternatingMap.sub_smul_mem_smul_span_range_pi` and
  {forward}`AlternatingMap.map_apply_eq_map_smul_pi_of_sub_mem`: specializations to coordinate
  spaces $`\kappa \to R` for finite $`\kappa`.

## Provenance

Adapted and generalized from the source's Grothendieck-symbol transformation lemma in grh-lean
(https://github.com/lsernau/grh-lean at commit
[e4a38e1fd292c45690e455458c58cca52d646a87](https://github.com/lsernau/grh-lean/commit/e4a38e1fd292c45690e455458c58cca52d646a87), Apache
2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean](https://github.com/lsernau/grh-lean/blob/e4a38e1fd292c45690e455458c58cca52d646a87/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean).
-/

public section

namespace AlternatingMap

section CommRing

variable {R ι P : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- If {lean}`∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)` for all $`i`, then
{lean}`ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_det_smul_mem_smul_span_range (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R)
    {f g : ι → M} (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) :
    ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω) := by
  rw [← ω.map_sum_smul N g]
  exact ω.toMultilinearMap.sub_mem_smul_span_range_of_sub_mem I h

/-- If {lean}`∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)` for all $`i` and
{lean}`N.det - c ∈ I`, then {lean}`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_of_det_sub_mem (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) := by
  have hsplit : ω f - c • ω g = (ω f - N.det • ω g) + (N.det - c) • ω g := by
    rw [sub_smul, sub_add_sub_cancel]
  exact hsplit ▸ Submodule.add_mem _ (ω.sub_det_smul_mem_smul_span_range I N h)
    (Submodule.smul_mem_smul hc (Submodule.subset_span ⟨g, rfl⟩))

/-- If {lean}`φ : P →+ Q` annihilates $`r \cdot \omega m` for $`r \in I`, then
$`f \equiv N(g, \operatorname{mod}(I) \cdot \top)` and $`\det N \equiv c \pmod{I}` imply
{lean}`φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_of_sub_mem {Q : Type*} [AddCommMonoid Q]
    (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → M, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) := by
  have hzero : φ (ω f - c • ω g) = 0 :=
    φ.map_eq_zero_of_mem_ideal_smul_span_range I ω hφ
      (ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N h hc)
  have hadd : φ (ω f - c • ω g) + φ (c • ω g) = φ (ω f) := by
    rw [← map_add, sub_add_cancel]
  rw [← hadd, hzero, zero_add]

end Module

/-- Coordinate-space specialization of {name}`sub_smul_mem_smul_span_range_of_det_sub_mem` for
finite {lean}`κ`: if {lean}`∀ i k, f i k - ∑ j, N i j * g j k ∈ I` and {lean}`N.det - c ∈ I`, then
{lean}`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_pi {κ : Type*} [Finite κ]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) :=
  ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N
    (fun i ↦ (Ideal.mem_smul_top_pi_iff I).mpr fun k ↦ by
      simpa [Finset.sum_apply, Ideal.smul_eq_mul, Ideal.mul_top] using h i k) hc

/-- Coordinate-space specialization of {name}`map_apply_eq_map_smul_of_sub_mem` for finite
{lean}`κ`: if {lean}`φ : P →+ Q` annihilates $`r \cdot \omega m` for $`r \in I`, then
$`f(i, k) \equiv \sum_j N(i, j) \cdot g(j, k) \pmod{I}` and $`\det N \equiv c \pmod{I}` imply
{lean}`φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_pi_of_sub_mem {κ Q : Type*} [Finite κ] [AddCommMonoid Q]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → κ → R, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) :=
  ω.map_apply_eq_map_smul_of_sub_mem I φ hφ N
    (fun i ↦ (Ideal.mem_smul_top_pi_iff I).mpr fun k ↦ by
      simpa [Finset.sum_apply, Ideal.smul_eq_mul, Ideal.mul_top] using h i k) hc

end CommRing

end AlternatingMap
