/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.StructureSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Comap maps of structure sheaves and restriction

For a ring homomorphism $`f \colon R \to S`, Mathlib's
{name}`AlgebraicGeometry.StructureSheaf.comap` applied to $`f`, $`U` and $`V` is the ring map from
the sections of the structure sheaf of $`\operatorname{Spec} R` on $`U` to those of
$`\operatorname{Spec} S` on $`V`, for opens with $`V \subseteq (\operatorname{Spec} f)^{-1} U`. This
file records that these maps commute with the restriction maps of both structure sheaves, which
makes the family of comap maps a morphism of sheaves from the structure sheaf of
$`\operatorname{Spec} R` to the pushforward of that of $`\operatorname{Spec} S`, and that
{name (full := AlgebraicGeometry.StructureSheaf.comap)}`comap` applied to $`f`, $`U` and $`V`
depends on $`f` only up to equality.

## Main results

* {forward}`AlgebraicGeometry.StructureSheaf.map_comp_comap`: restricting after a comap map is a
  comap map.
* {forward}`AlgebraicGeometry.StructureSheaf.comap_comp_map`: a comap map after restricting is a
  comap map.
* {forward}`AlgebraicGeometry.StructureSheaf.comap_congr`: equal ring homomorphisms have equal comap
  maps.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.StructureSheaf

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restricting from {lean}`V` to $`W \subseteq V` after the comap map
$`\Gamma(\operatorname{Spec} R, U) \to \Gamma(\operatorname{Spec} S, V)` gives the comap map
$`\Gamma(\operatorname{Spec} R, U) \to \Gamma(\operatorname{Spec} S, W)`. -/
theorem map_comp_comap (f : R →+* S) (U : Opens (PrimeSpectrum.Top R))
    {V W : Opens (PrimeSpectrum.Top S)} (h : V.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier)
        (i : W ⟶ V) :
    ((Spec.structureSheaf S).obj.map i.op).hom.comp (comap f U V h) =
      comap f U W fun _ hp ↦ h (leOfHom i hp) := by
  rw [← comap_id_eq_map]
  exact (comap_comp f (RingHom.id S) U V W _ _).symm

/-- Restricting from {lean}`U` to $`U' \subseteq U` before the comap map
$`\Gamma(\operatorname{Spec} R, U') \to \Gamma(\operatorname{Spec} S, W)` gives the comap map
$`\Gamma(\operatorname{Spec} R, U) \to \Gamma(\operatorname{Spec} S, W)`. -/
theorem comap_comp_map (f : R →+* S) {U U' : Opens (PrimeSpectrum.Top R)}
    (W : Opens (PrimeSpectrum.Top S)) (h : W.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U'.carrier)
        (i : U' ⟶ U) :
    (comap f U' W h).comp ((Spec.structureSheaf R).obj.map i.op).hom =
      comap f U W (h.trans fun _ hp ↦ leOfHom i hp) := by
  rw [← comap_id_eq_map]
  exact (comap_comp (RingHom.id R) f U U' W _ _).symm

/-- Equal ring homomorphisms have equal comap maps; this transports a comap map along an equation
between ring homomorphisms. -/
theorem comap_congr {f g : R →+* S} (hfg : f = g) (U : Opens (PrimeSpectrum.Top R))
    (V : Opens (PrimeSpectrum.Top S)) (hf : V.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier)
    (hg : V.carrier ⊆ PrimeSpectrum.comap g ⁻¹' U.carrier) : comap f U V hf = comap g U V hg := by
  subst hfg
  rfl

end AlgebraicGeometry.StructureSheaf
