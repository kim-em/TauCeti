/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The derived tensor product on $`D(\mathcal{O}_X)`

For a scheme $`X`, the K-flat complexes of $`\mathcal{O}_X`-modules form a left derivability
structure
({forward}`TauCeti.AlgebraicGeometry.Coherent.isLeftDerivabilityStructure_kFlat_localizerMorphism`),
so the derived tensor product {name}`TauCeti.derivedTensor` applied to
{name}`AlgebraicGeometry.Scheme.Modules` of $`X` exists on the unbounded derived category
$`D(\mathcal{O}_X)`, stated on {name}`AlgebraicGeometry.Scheme.Modules` of $`X` itself rather than
on the unfolded category of sheaves of modules over {name}`AlgebraicGeometry.Scheme.ringCatSheaf` of
$`X`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Coherent

variable (X : Scheme.{u})

/-- K-flat complexes of $`\mathcal{O}_X`-modules form a left derivability structure, so the derived
tensor product exists on $`D(\mathcal{O}_X)`. This is the site-level instance for the structure
sheaf of {lean}`X`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism :
    (CochainComplex.KFlat.localizerMorphism X.Modules).IsLeftDerivabilityStructure :=
  CochainComplex.KFlat.instIsLeftDerivabilityStructureLocalizerMorphismSheafOfModules
    (R := X.sheaf)

end TauCeti.AlgebraicGeometry.Coherent
