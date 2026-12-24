/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Restriction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option doc.verso true

/-!
# The map of fundamental groups along
$`\operatorname{Spec} \mathbb{F}_{p^2} \to \operatorname{Spec} \mathbb{F}_p`

For $`f : \operatorname{Spec} \mathbb{F}_{p^2} \to \operatorname{Spec} \mathbb{F}_p` and the
geometric point given by an algebraic closure $`\Omega` of $`\mathbb{F}_{p^2}`, the induced map
$`\pi_1(\operatorname{Spec} \mathbb{F}_{p^2}, x) \to \pi_1(\operatorname{Spec} \mathbb{F}_p, x \gg f)`
is injective, its image has index two, and so it is not surjective. Here $`\mathbb{F}_{p^2}` is
{name}`GaloisField` applied to $`p` and $`2`, and $`\Omega` is its {name}`AlgebraicClosure`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.FiniteEtaleScheme

namespace TauCeti.Examples.FiniteEtaleGaloisRestriction

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => AlgebraicClosure (GaloisField p 2)

instance instIsGaloisZModAlgebraicClosure : IsGalois (ZMod p) Ω := {}

/-- The map
$`\pi_1(\operatorname{Spec} \mathbb{F}_{p^2}) \to \pi_1(\operatorname{Spec} \mathbb{F}_p)` is
injective. -/
theorem injective :
    Function.Injective (mapAutFiber
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
      (Spec.algebraMap_comp_algebraMap (ZMod p) (GaloisField p 2) Ω)) :=
  mapAutFiber_spec_injective _ _ _

/-- The image of
$`\pi_1(\operatorname{Spec} \mathbb{F}_{p^2}) \to \pi_1(\operatorname{Spec} \mathbb{F}_p)` has index
two. -/
theorem index_range :
    (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
      (Spec.algebraMap_comp_algebraMap (ZMod p) (GaloisField p 2) Ω)).toMonoidHom.range.index
        = 2 := by
  rw [index_range_mapAutFiber_spec, GaloisField.finrank p two_ne_zero]

/-- The map
$`\pi_1(\operatorname{Spec} \mathbb{F}_{p^2}) \to \pi_1(\operatorname{Spec} \mathbb{F}_p)` is not
surjective. -/
theorem not_surjective :
    ¬ Function.Surjective (mapAutFiber
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
      (Spec.algebraMap_comp_algebraMap (ZMod p) (GaloisField p 2) Ω)) := by
  rw [mapAutFiber_spec_surjective_iff_finrank_eq_one, GaloisField.finrank p two_ne_zero]
  decide

end TauCeti.Examples.FiniteEtaleGaloisRestriction
