/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Classical local systems embed fully faithfully into DG local systems

On a path-connected pointed space $`(X, x)`, the functor
$`\operatorname{classicalDGLocalSystemFunctor}(R, x)` from classical local systems to DG local
systems over $`C_*(\Omega_x X; R)` is fully faithful.

Faithfulness is
{name (full := TauCeti.classicalDGLocalSystemMap_injective)}`classicalDGLocalSystemMap_injective`.
For fullness, a morphism $`f : L_x \to L'_x` of DG local systems commutes with the action of the
point chain of every Moore loop; that chain acts by the monodromy of the class of the loop
({name (full := TauCeti.classicalAction_lof_ofCube)}`classicalAction_lof_ofCube`), and every class
of $`\pi_1(X, x)` is the class of a Moore loop, so $`f` commutes with the monodromy. An equivariant
map between the fibers at the basepoint extends to a morphism of local systems by transport along
paths from the basepoint ({name}`TauCeti.Groupoid.natTransOfEnd`), and the extension induces $`f`.

## Main definitions

* {forward}`TauCeti.classicalDGLocalSystemFunctorFullyFaithful`: the functor from classical to DG
  local systems is fully faithful.

## Main results

* {forward}`TauCeti.classicalDGLocalSystem_hom_naturality`: a morphism of DG local systems commutes
  with the monodromy.

The extension of an equivariant map is a private construction: the interface is the
{name}`CategoryTheory.Functor.Full` instance, so that the round trips are those of
{name}`CategoryTheory.Functor.preimage`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 7.
* G. W. Whitehead, _Elements of Homotopy Theory_, Graduate Texts in Mathematics 61, Springer,
  1978, Chapter VI, §1 (local systems on a path-connected space and $`\pi_1`-modules).
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X}

/-- *A morphism of DG local systems commutes with the monodromy*: the monodromy of a class
$`g \in \pi_1(X, x)` is the action of the point chain of a Moore loop of class $`g^{-1}`. -/
theorem classicalDGLocalSystem_hom_naturality {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L') (g : FundamentalGroup X x)
    (m : L.obj (FundamentalGroupoid.mk x)) :
    f (L.map g.asHom m) = L'.map g.asHom (f m) := by
  obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective x g⁻¹
  let a := cubicalChainPoint (MooreLoopSpace X x) R γ
  have hL := classicalAction_lof_ofCube L (SingularCube.point γ)
  have hL' := classicalAction_lof_ofCube L' (SingularCube.point γ)
  rw [SingularCube.point_apply, hγ, inv_inv, ← cubicalChainPoint_def] at hL hL'
  exact (congrArg f (LinearMap.congr_fun hL m).symm).trans
    ((map_smul f (op a) m).trans (LinearMap.congr_fun hL' (f m)))

/-- The underlying linear map of a morphism of DG local systems, between the fibers. -/
-- The carrier of `classicalDGLocalSystem x L` is the fiber `L_x` by definition, so the forgetful
-- image of `f` is retyped as a morphism between the fibers; `fiberHom_apply` records this.
private def fiberHom {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L') :
    L.obj (FundamentalGroupoid.mk x) ⟶ L'.obj (FundamentalGroupoid.mk x) :=
  ModuleCat.ofHom (DGRightModuleCat.forgetToModuleCat.map f).hom

private theorem fiberHom_apply {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L')
    (m : L.obj (FundamentalGroupoid.mk x)) : fiberHom f m = f m :=
  rfl

variable [PathConnectedSpace X]

/-- The preimage of a morphism of DG local systems: on a path-connected space, a morphism
$`f : L_x \to L'_x` of DG local systems commutes with the monodromy, so it extends to a morphism of
local systems $`L \longrightarrow L'` by transport along paths from the basepoint. -/
private def classicalDGLocalSystemPreimage {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L') : L ⟶ L' :=
  Groupoid.natTransOfEnd (FundamentalGroupoid.nonempty_hom _) (fiberHom f) fun g ↦ by
    ext m
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, fiberHom_apply, fiberHom_apply]
    exact classicalDGLocalSystem_hom_naturality f (FundamentalGroup.fromArrow g) m

/-- The component of the preimage at the basepoint is the given morphism. -/
private theorem classicalDGLocalSystemPreimage_app_mk_apply
    {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L')
    (m : L.obj (FundamentalGroupoid.mk x)) :
    (classicalDGLocalSystemPreimage f).app (FundamentalGroupoid.mk x) m = f m := by
  rw [classicalDGLocalSystemPreimage, Groupoid.natTransOfEnd_app_self, fiberHom_apply]

/-- The preimage induces the given morphism of DG local systems. -/
private theorem classicalDGLocalSystemMap_preimage
    {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L') :
    classicalDGLocalSystemMap (classicalDGLocalSystemPreimage f) = f :=
  DGRightModuleCat.hom_ext (M := classicalDGLocalSystem x L) (N := classicalDGLocalSystem x L')
    fun m ↦ (classicalDGLocalSystemMap_apply _ m).trans
      (classicalDGLocalSystemPreimage_app_mk_apply f m)

variable (R x) in
/-- On a path-connected space, the functor from classical to DG local systems is full. -/
instance : (classicalDGLocalSystemFunctor R x).Full where
  map_surjective f := ⟨classicalDGLocalSystemPreimage f, classicalDGLocalSystemMap_preimage f⟩

variable (R x) in
/-- *Classical local systems are DG local systems*: on a path-connected space, the functor
from classical local systems to DG local systems over $`C_*(\Omega_x X; R)` is fully faithful. -/
def classicalDGLocalSystemFunctorFullyFaithful :
    (classicalDGLocalSystemFunctor.{u, w} R x).FullyFaithful :=
  .ofFullyFaithful _

end TauCeti
