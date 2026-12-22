/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative Hopf module structures on a graded ring with connected spectrum

Let $`(A, \mathcal{A})` be a $`\mathbb{Z}`-graded commutative ring, made a comodule algebra over
$`R[\mathbb{Z}] = R[T; T^{-1}]` by {name}`TauCeti.GradedAlgebra.comoduleAlgebra`. By
{name}`TauCeti.GradedAlgebra.relativeHopfModuleEquiv`, a relative Hopf module structure on the
$`A`-module $`A` is a grading of $`A` compatible with $`\mathcal{A}`. When the prime spectrum of
$`A` is connected, such a grading has a homogeneous unit
({name}`TauCeti.GradedAlgebra.exists_isUnit_mem_of_connected`), so the coaction has a unit $`u` of
some weight $`d`.

## Main results

* {forward}`TauCeti.GradedAlgebra.exists_isUnit_coact_eq_of_connected`: over a $`\mathbb{Z}`-graded
  commutative ring with connected spectrum, every relative Hopf module structure on $`A` itself has
  a unit of some weight.

## References

* D. Mumford, J. Fogarty, F. Kirwan, _Geometric Invariant Theory_, 3rd ed., Chapter 1, §3
  (linearisations of line bundles).
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜] [PreconnectedSpace (PrimeSpectrum A)]

/-- *On a connected spectrum, a relative Hopf module structure on {lean}`A` has a homogeneous unit.*
Over a $`\mathbb{Z}`-graded commutative ring $`(A, \mathcal{A})` with connected prime spectrum,
every relative Hopf module structure on the {lean}`A`-module {lean}`A`, over the comodule algebra of
{lean}`𝒜`, has a unit $`u` of some weight $`d`; multiplication by $`u` then identifies it with the
shift of {lean}`𝒜` by $`-d` ({name}`TauCeti.eq_map_mulLeft_of_isUnit_mem`). -/
theorem exists_isUnit_coact_eq_of_connected (c : Comodule R (AddMonoidAlgebra R ℤ) A)
    (hc : letI := comoduleAlgebra 𝒜; letI := c;
      IsRelativeHopfModule R (AddMonoidAlgebra R ℤ) A A) :
    ∃ d : ℤ, ∃ u : A, IsUnit u ∧ c.coact u = u ⊗ₜ[R] AddMonoidAlgebra.single d 1 := by
  have hℳ := (relativeHopfModuleEquiv 𝒜 A ⟨c, hc⟩).property
  rw [coe_relativeHopfModuleEquiv_apply] at hℳ
  obtain ⟨hint, hsmul⟩ := hℳ
  let := c
  let := hint.chooseDecomposition
  obtain ⟨d, u, hu, hmem⟩ := exists_isUnit_mem_of_connected 𝒜 (Comodule.addWeightSpace R ℤ A)
  exact ⟨d, u, hu, Comodule.mem_addWeightSpace.mp hmem⟩

end TauCeti.GradedAlgebra
