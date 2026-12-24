/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.NormalizedTransport.Counit
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.NormalizedTransport.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# The biequivalence between equivariant groupoid lifts and normalized transports

Normalizing an equivariant groupoid lift $`L` conjugates its joint functors by chosen quasi-inverses
of its prescribed-fiber comparisons, giving the pseudofunctor
{forward}`TauCeti.EquivariantGroupoidLift.normalizationPseudofunctor` of $`\mathrm{actions}` from
the bicategory {name}`TauCeti.EquivariantGroupoidLift` of $`\mathrm{actions}` to the locally
discrete bicategory {name}`CategoryTheory.LocallyDiscrete` on
{name}`TauCeti.EquivariantGroupoidLift.NormalizedTransport` of $`\mathrm{actions}`.
Reconstructing a lift with identity fiber comparisons gives the pseudofunctor
{forward}`TauCeti.EquivariantGroupoidLift.reconstructionPseudofunctor` of $`\mathrm{actions}` in the
opposite direction.

Combining the unit equivalence
{name}`TauCeti.EquivariantGroupoidLift.normalizationUnitEquiv` of $`\mathrm{actions}`, from the
identity pseudofunctor {name}`CategoryTheory.Pseudofunctor.id` on the lifts to the composite of
normalization followed by reconstruction, with the counit equivalence
{name}`TauCeti.EquivariantGroupoidLift.normalizationCounitEquiv` of $`\mathrm{actions}`, from the
composite of reconstruction followed by normalization to the identity pseudofunctor on the locally
discrete bicategory of normalized transports, packages these mutually quasi-inverse constructions
into {forward}`TauCeti.EquivariantGroupoidLift.normalizationBiequivalence` of $`\mathrm{actions}`.

## Main definitions

* {forward}`TauCeti.EquivariantGroupoidLift.normalizationBiequivalence`: the biequivalence between
  {name}`TauCeti.EquivariantGroupoidLift` of $`\mathrm{actions}` and the locally discrete
  bicategory on {name}`TauCeti.EquivariantGroupoidLift.NormalizedTransport` of $`\mathrm{actions}`.

## References

* Niles Johnson and Donald Yau, _2-Dimensional Categories_, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): biequivalences, strong transformations, and
  pointwise equivalences in pseudofunctor bicategories.
* Edward Frenkel, _Langlands Correspondence for Loop Groups_, Cambridge Studies in Advanced
  Mathematics 103 (2007): equivariant families of categories over parameter groupoids.
-/

public section

universe w v u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory Bicategory

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  (actions : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w})

/-- The biequivalence between the bicategory of equivariant groupoid lifts and the locally discrete
bicategory of normalized transports on the prescribed fibers. -/
-- Expose the projections as `implicit_reducible` so the unit and counit equations retain their
-- pseudofunctor endpoints and unify in implicit type positions under `simp`.
@[implicit_reducible, expose] noncomputable def normalizationBiequivalence :
    TauCeti.Biequivalence (EquivariantGroupoidLift Γ actions)
      (LocallyDiscrete (NormalizedTransport Γ actions)) where
  functor := normalizationPseudofunctor actions
  inverse := reconstructionPseudofunctor actions
  unitEquiv := normalizationUnitEquiv actions
  counitEquiv := normalizationCounitEquiv actions

@[simp]
lemma normalizationBiequivalence_functor :
    (normalizationBiequivalence actions).functor = normalizationPseudofunctor actions :=
  (rfl)

@[simp]
lemma normalizationBiequivalence_inverse :
    (normalizationBiequivalence actions).inverse = reconstructionPseudofunctor actions :=
  (rfl)

@[simp]
lemma normalizationBiequivalence_unitEquiv :
    (normalizationBiequivalence actions).unitEquiv = normalizationUnitEquiv actions :=
  (rfl)

@[simp]
lemma normalizationBiequivalence_counitEquiv :
    (normalizationBiequivalence actions).counitEquiv = normalizationCounitEquiv actions :=
  (rfl)

end TauCeti.EquivariantGroupoidLift
