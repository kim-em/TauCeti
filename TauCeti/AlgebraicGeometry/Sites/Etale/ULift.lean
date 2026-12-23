/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.CategoryTheory.Sites.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting the universe of abelian group and module coefficients on the small étale site

For a scheme $`X`, the universe lift
{name}`AddCommGrpCat.uliftFunctor`, a functor
$`\mathrm{AddCommGrpCat}_{u} \to \mathrm{AddCommGrpCat}_{\max(u, w)}`, preserves sheafification
on the small affine étale site, which is essentially small
({forward (full := AlgebraicGeometry.Scheme.AffineEtale.preservesSheafification_topology_addCommGrpCat_uliftFunctor)}`Scheme.AffineEtale.preservesSheafification_topology_addCommGrpCat_uliftFunctor`),
and hence on the small étale site, of which the small affine étale site is a dense subsite
({forward (full := AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor)}`Scheme.preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor`).
Both follow from the small-site case
{name}`CategoryTheory.GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor`
through Mathlib's {name}`CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`. The
same holds for modules over a ring $`\Lambda : \operatorname{Type} u` with
{name}`ModuleCat.uliftFunctor` applied to $`\Lambda`
({forward (full := AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology_moduleCat_uliftFunctor)}`Scheme.preservesSheafification_smallEtaleTopology_moduleCat_uliftFunctor`).
-/

public section

open CategoryTheory

universe w u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The universe lift of abelian groups preserves sheafification on the small affine étale site,
which is essentially small. -/
instance AffineEtale.preservesSheafification_topology_addCommGrpCat_uliftFunctor :
    (AffineEtale.topology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} :=
  inferInstance

/-- The universe lift of abelian groups preserves sheafification on the small étale site, of
which the small affine étale site is a dense subsite. -/
instance preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor :
    (smallEtaleTopology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} :=
  have : ((AffineEtale.Spec X).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (AffineEtale.topology X) (smallEtaleTopology X)).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _
  GrothendieckTopology.PreservesSheafification.transport (A := AddCommGrpCat.{u})
    (smallEtaleTopology X) (AffineEtale.topology X) (AffineEtale.Spec X)
    AddCommGrpCat.{max u w} _

variable (Λ : Type u) [Ring Λ]

/-- The universe lift of modules preserves sheafification on the small étale site, of which the
small affine étale site is a dense subsite. -/
instance preservesSheafification_smallEtaleTopology_moduleCat_uliftFunctor :
    (smallEtaleTopology X).PreservesSheafification (ModuleCat.uliftFunctor.{w, u} Λ) :=
  have : ((AffineEtale.Spec X).sheafPushforwardContinuous (ModuleCat.{max u w} Λ)
      (AffineEtale.topology X) (smallEtaleTopology X)).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _
  GrothendieckTopology.PreservesSheafification.transport (A := ModuleCat.{u} Λ)
    (smallEtaleTopology X) (AffineEtale.topology X) (AffineEtale.Spec X)
    (ModuleCat.{max u w} Λ) _

end AlgebraicGeometry.Scheme
