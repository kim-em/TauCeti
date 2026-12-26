/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting a composition series along a semilinear map

Let $`\sigma \colon R \to R_2` be a surjective ring homomorphism ($`\sigma` is surjective). An
injective semilinear map $`f \colon M \to N` over $`\sigma` carries the submodules of $`M` to
submodules of $`N` and preserves coverings ({name}`Submodule.map_covBy_of_injective`), so it carries
a composition series of $`R`-submodules of $`M` to one of $`R_2`-submodules of $`N`:
{forward}`TauCeti.mapCompositionSeriesOfInjective`. A surjective one pulls the submodules of $`N`
back to submodules of $`M` and preserves coverings ({name}`Submodule.comap_covBy_of_surjective`), so
it carries a composition series of $`R_2`-submodules of $`N` back to one of $`R`-submodules of $`M`:
{forward}`TauCeti.comapCompositionSeriesOfSurjective`. This file records only how the transported
series is built (its length, terms and endpoints).

For a linear map $`f \colon M \to N` of $`R`-modules over a single ring (the case $`\sigma` equal to
{name}`RingHom.id` of $`R`), the transported series also keeps the _factors_ themselves, and not
just their number: this is the identification of subquotients
{name (scope := "TauCeti.Algebra.Module.Submodule.Quotient.Basic")}`LinearMap.mapSubquotientEquivOfInjective`,
respectively
{name (scope := "TauCeti.Algebra.Module.Submodule.Quotient.Basic")}`LinearMap.comapSubquotientEquivOfSurjective`,
of {module -checked}`TauCeti.Algebra.Module.Submodule.Quotient.Basic`, which are stated only for
such linear maps.

Taking $`f` to be a linear equivalence, this is what makes an invariant read off a composition
series an invariant of the isomorphism class of the ambient module; the Jordan-Hölder multiplicities
of {module -checked}`TauCeti.RingTheory.CompositionSeries.Multiplicity` are the consumer this was
written for, and {module -checked}`TauCeti.RingTheory.CompositionSeries.Additivity` is the consumer
that needs the two one-sided forms, for the inclusion of a submodule and the projection onto a
quotient.

## Main definitions

* {forward}`TauCeti.mapCompositionSeriesOfInjective`: the image of a composition series under an
  injective semilinear map.
* {forward}`TauCeti.comapCompositionSeriesOfSurjective`: the preimage of a composition series under
  a surjective semilinear map.

## References

The two transports are exactly the anonymous {tactic}`let`s inside the proof of Mathlib's
{name (scope := "Mathlib.RingTheory.Length")}`Module.length_eq_add_of_exact`
({module -checked}`Mathlib.RingTheory.Length`, by Andrew Yang), packaged here as named definitions
with an API so that, for linear maps, they can be shown to preserve the factors themselves and not
just their number.
-/

public section

namespace TauCeti

variable {R R₂ M N : Type*} [Ring R] [Ring R₂] {σ : R →+* R₂} [RingHomSurjective σ]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R₂ N]

/-- The image of a composition series of {lean}`M` under an injective semilinear map
{lean}`f : M →ₛₗ[σ] N`. -/
def mapCompositionSeriesOfInjective (f : M →ₛₗ[σ] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) : CompositionSeries (Submodule R₂ N) :=
  s.map ⟨fun A => A.map f, Submodule.map_covBy_of_injective hf⟩

@[simp]
theorem mapCompositionSeriesOfInjective_length (f : M →ₛₗ[σ] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) :
    (mapCompositionSeriesOfInjective f hf s).length = s.length :=
  (rfl)

/-- The term of the transported series at an index is the image of the term of {lean}`s` at that
same index, transported along {name}`TauCeti.mapCompositionSeriesOfInjective_length`. -/
@[simp]
theorem mapCompositionSeriesOfInjective_apply (f : M →ₛₗ[σ] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M))
    (i : Fin ((mapCompositionSeriesOfInjective f hf s).length + 1)) :
    mapCompositionSeriesOfInjective f hf s i =
      (s (i.cast (by rw [mapCompositionSeriesOfInjective_length]))).map f :=
  (rfl)

@[simp]
theorem head_mapCompositionSeriesOfInjective (f : M →ₛₗ[σ] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) :
    (mapCompositionSeriesOfInjective f hf s).head = s.head.map f :=
  (rfl)

@[simp]
theorem last_mapCompositionSeriesOfInjective (f : M →ₛₗ[σ] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) :
    (mapCompositionSeriesOfInjective f hf s).last = s.last.map f :=
  (rfl)

/-- The preimage of a composition series of {lean}`N` under a surjective semilinear map
{lean}`f : M →ₛₗ[σ] N`. -/
def comapCompositionSeriesOfSurjective (f : M →ₛₗ[σ] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R₂ N)) : CompositionSeries (Submodule R M) :=
  s.map ⟨fun A => A.comap f, Submodule.comap_covBy_of_surjective hf⟩

@[simp]
theorem comapCompositionSeriesOfSurjective_length (f : M →ₛₗ[σ] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R₂ N)) :
    (comapCompositionSeriesOfSurjective f hf s).length = s.length :=
  (rfl)

/-- The term of the transported series at an index is the preimage of the term of {lean}`s` at that
same index, transported along {name}`TauCeti.comapCompositionSeriesOfSurjective_length`. -/
@[simp]
theorem comapCompositionSeriesOfSurjective_apply (f : M →ₛₗ[σ] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R₂ N))
    (i : Fin ((comapCompositionSeriesOfSurjective f hf s).length + 1)) :
    comapCompositionSeriesOfSurjective f hf s i =
      (s (i.cast (by rw [comapCompositionSeriesOfSurjective_length]))).comap f :=
  (rfl)

@[simp]
theorem head_comapCompositionSeriesOfSurjective (f : M →ₛₗ[σ] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R₂ N)) :
    (comapCompositionSeriesOfSurjective f hf s).head = s.head.comap f :=
  (rfl)

@[simp]
theorem last_comapCompositionSeriesOfSurjective (f : M →ₛₗ[σ] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R₂ N)) :
    (comapCompositionSeriesOfSurjective f hf s).last = s.last.comap f :=
  (rfl)

end TauCeti
