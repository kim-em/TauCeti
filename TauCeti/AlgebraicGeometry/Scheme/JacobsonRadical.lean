/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Spectrum.Prime.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Points over the Jacobson radical of an affine base

Let $`J` be an ideal of $`R` contained in its Jacobson radical. For a closed map
$`f : X \to \operatorname{Spec} R`, every point $`x` of $`X` specializes to a point whose image lies
in $`V(J)` ({name}`IsClosedMap.exists_specializes_le_asIdeal`, in
{module}`TauCeti.RingTheory.Spectrum.Prime.Topology`).

Consequently, for a morphism of schemes $`f : X \longrightarrow \operatorname{Spec} R` that is a
closed map, for instance a universally closed one, an open subset of $`X` containing the inverse
image of $`V(J)`, the image of the base change $`X \times_R (R / J) \longrightarrow X`, is all of
$`X` ({forward}`TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`). For a local ring $`R`
and $`J` its maximal ideal, this inverse image is the closed fibre.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- *An open set containing the inverse image of $`V(J)` is everything.* Let
$`f : X \longrightarrow \operatorname{Spec} R` be a closed map, for instance a universally closed
morphism, and {lean}`J` an ideal of {lean}`R` contained in the Jacobson radical. An open subset of
{lean}`X` containing the image of the base change $`X \times_R (R / J) \longrightarrow X`, that is
the inverse image of $`V(J)`, is all of {lean}`X`. -/
theorem eq_top_of_forall_pullback_fst_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) {J : Ideal R} (hJ : J ≤ Ring.jacobson R)
    (W : X.Opens)
    (hW : ∀ y, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) y ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  -- The point `y` lies over `V(J)`, the image of `Spec (R ⧸ J)`, so it comes from the base change.
  have hrange : f y ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ J))) := by
    rw [Ideal.Quotient.algebraMap_eq,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 hy
  obtain ⟨z, rfl⟩ : y ∈ Set.range (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))))) := by
    rw [Scheme.Pullback.range_fst]
    exact hrange
  exact hxy.mem_open W.isOpen (hW z)

end TauCeti.AlgebraicGeometry
