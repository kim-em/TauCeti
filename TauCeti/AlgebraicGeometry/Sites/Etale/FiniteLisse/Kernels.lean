/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels and cokernels of finite lisse étale sheaves

Let $`S` be a scheme and $`\Lambda` a ring. This file shows that finite lisse étale sheaves of
$`\Lambda`-modules on $`S` ({name}`CategoryTheory.Sheaf.IsFiniteLisse`) are closed under cokernels,
and under kernels when $`\Lambda` is Noetherian (for instance finite):

* {forward}`CategoryTheory.Sheaf.IsFiniteLisse.kernel`: the kernel of a morphism of finite lisse
  sheaves is finite lisse when $`\Lambda` is Noetherian.
* {forward}`CategoryTheory.Sheaf.IsFiniteLisse.cokernel`: the cokernel of a morphism of finite lisse
  sheaves is finite lisse.
* {forward}`CategoryTheory.Sheaf.isClosedUnderKernels_isFiniteLisse`,
  {forward}`CategoryTheory.Sheaf.isClosedUnderCokernels_isFiniteLisse`: the same statements as
  closure properties of the object property {name}`CategoryTheory.Sheaf.IsFiniteLisse`.

These are the étale cases of the statements for locally constant sheaves of finite type on a site
({name}`CategoryTheory.Sheaf.IsLocallyConstantIn.kernel`,
{name}`CategoryTheory.Sheaf.IsLocallyConstantIn.cokernel`). The cokernel statement uses that
restricting étale sheaves to {name}`CategoryTheory.Over` $`U` preserves cokernels: it is a left
adjoint ({name}`AlgebraicGeometry.Scheme.Etale.isLeftAdjoint_overPullback`), since up to the
equivalence {name}`AlgebraicGeometry.Scheme.Etale.overSheafEquiv` it is the inverse image along the
étale morphism $`U \longrightarrow S`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé IX, §2.
* The Stacks Project, Section 59.64, Locally constant sheaves.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- *Kernels of finite lisse sheaves.* Over a Noetherian ring {lean}`Λ`, the kernel of a morphism of
finite lisse étale sheaves of {lean}`Λ`-modules is finite lisse. -/
theorem IsFiniteLisse.kernel [IsNoetherianRing Λ]
    {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : F.IsFiniteLisse)
    (hG : G.IsFiniteLisse) (φ : F ⟶ G) : (kernel φ).IsFiniteLisse :=
  IsLocallyConstantIn.kernel hF hG φ

/-- *Cokernels of finite lisse sheaves.* The cokernel of a morphism of finite lisse étale
sheaves of {lean}`Λ`-modules is finite lisse. -/
theorem IsFiniteLisse.cokernel {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (hF : F.IsFiniteLisse) (hG : G.IsFiniteLisse) (φ : F ⟶ G) : (cokernel φ).IsFiniteLisse :=
  IsLocallyConstantIn.cokernel hF hG φ

/-- Finite lisse étale sheaves over a Noetherian coefficient ring are closed under kernels. -/
instance isClosedUnderKernels_isFiniteLisse [IsNoetherianRing Λ] :
    ObjectProperty.IsClosedUnderKernels
      (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))) where
  kernels_le := by
    rintro _ ⟨φ, k, hk, hF, hG⟩
    exact (hF.kernel hG φ).of_iso (limit.isoLimitCone ⟨k, hk⟩)

/-- Finite lisse étale sheaves are closed under cokernels. -/
instance isClosedUnderCokernels_isFiniteLisse :
    ObjectProperty.IsClosedUnderCokernels
      (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))) where
  cokernels_le := by
    rintro _ ⟨φ, k, hk, hF, hG⟩
    exact (hF.cokernel hG φ).of_iso (colimit.isoColimitCocone ⟨k, hk⟩)

end CategoryTheory.Sheaf
