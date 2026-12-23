/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersection forms on the second homology

The intersection form of a closed oriented four-manifold $`X` is a symmetric $`\mathbb{Z}`-bilinear
form on $`H_2(X; \mathbb{Z})` ({name}`TauCeti.secondHomology` of $`X`). This file names the type of
such forms, {forward}`TauCeti.IntersectionForm` of $`X`, and their symmetry,
{forward}`TauCeti.IntersectionForm.IsSymm`.

They are bilinear for the $`\mathbb{Z}`-module structure {name}`AddCommGroup.toIntModule`, the one
the abstract counts and cycles over an additive group use, rather than for the {lean}`ModuleCat ℤ`
structure of $`\operatorname{secondHomology}(X)`, which agrees with it only propositionally. Naming
the forms with this instance spares their consumers a local instance override.

## Main definitions

* {forward}`TauCeti.IntersectionForm` of $`X`: the $`\mathbb{Z}`-bilinear forms on
  $`H_2(X; \mathbb{Z})`.
* {forward}`TauCeti.IntersectionForm.IsSymm`: symmetry of such a form.
-/

public section

namespace TauCeti

/-- The $`\mathbb{Z}`-bilinear forms on $`H_2(X; \mathbb{Z})`, such as the intersection form of a
closed oriented four-manifold {lean}`X`. They are bilinear for the $`\mathbb{Z}`-module structure
{name}`AddCommGroup.toIntModule`, the one the abstract counts and cycles over an additive group use,
rather than for the {lean}`ModuleCat ℤ` structure of {lean}`secondHomology X`, which agrees with it
only propositionally. -/
abbrev IntersectionForm (X : Type) [TopologicalSpace X] : Type :=
  @LinearMap.BilinForm ℤ _ (secondHomology X) _ (AddCommGroup.toIntModule _)

/-- An intersection form {lean}`B : TauCeti.IntersectionForm X` is *symmetric*,
{name}`LinearMap.BilinForm.IsSymm` for the $`\mathbb{Z}`-module structure
{name}`AddCommGroup.toIntModule`. -/
abbrev IntersectionForm.IsSymm {X : Type} [TopologicalSpace X] (B : IntersectionForm X) : Prop :=
  @LinearMap.BilinForm.IsSymm ℤ (secondHomology X) _ _ (AddCommGroup.toIntModule _) B

end TauCeti
