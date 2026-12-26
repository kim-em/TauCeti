/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RepresentationTheory.Rep.Iso
import scripts.DocRoles

set_option doc.verso true

/-!
# Free representations: retracts and group-algebra bases

The canonical morphism $`\operatorname{free}(k, G, A) \to A`, {name}`Rep.freeLift` applied to
$`\operatorname{id}`, sending the generator at $`a : A` to $`a`, is an epimorphism
({forward}`Rep.epi_freeLift_id`). Splitting it gives, for a projective representation $`A`,
a retraction of the free representation on the underlying type of $`A` onto $`A`
({forward}`Rep.retractFree`), whose retraction is {name (full := Rep.freeLift)}`freeLift` applied
to $`\operatorname{id}` ({forward}`Rep.retractFree_r`).

An isomorphism $`e : V \cong \operatorname{free}(k, G, \alpha)` makes the $`k[G]`-module of $`V`,
its image under {name}`Rep.toModuleMonoidAlgebra`, free, with basis
{forward}`Rep.asModuleBasisOfIsoFree` applied to $`e` indexed by $`\alpha`: the basis vector at $`a`
corresponds to the generator $`\operatorname{single}(a, \operatorname{single}(1, 1))`, and the
coordinates of a vector are its image under $`e` in $`\alpha \to_0 k[G]`. The $`k[G]`-linear map
attached to a morphism of representations then sends a basis vector to the vector whose
coordinates are read off in the free representations
({forward}`Rep.asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map`).
This is how a complex of free representations, such as the cellular chains of a regular cover,
becomes a based complex over the group algebra.
-/

public section

universe u v

namespace Rep

open CategoryTheory

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- The canonical morphism from the free representation on the underlying type of {lean}`A` to
{lean}`A`, sending the generator at $`a` to $`a`, is an epimorphism. -/
instance epi_freeLift_id (A : Rep.{max u v} k G) : Epi (freeLift k G A id) :=
  (epi_iff_surjective _).2 fun x ↦ ⟨Finsupp.single x (MonoidAlgebra.single 1 1), by simp⟩

/-- A projective representation is a retract of the free representation on its underlying type, by
splitting the canonical epimorphism {name (full := Rep.freeLift)}`freeLift` applied to
$`\operatorname{id}`. -/
noncomputable def retractFree (A : Rep.{max u v} k G) [Projective A] :
    Retract A (free k G A) where
  i := Projective.factorThru (𝟙 A) (freeLift k G A id)
  r := freeLift k G A id
  retract := Projective.factorThru_comp _ _

/-- The retraction of {lean}`retractFree A` is the canonical morphism
{name (full := Rep.freeLift)}`freeLift` applied to $`\operatorname{id}`. -/
@[simp]
theorem retractFree_r (A : Rep.{max u v} k G) [Projective A] :
    (retractFree A).r = freeLift k G A id := by
  rw [retractFree]

section Basis

open Finsupp

variable {k G : Type u} [CommRing k] [Monoid G] {α β : Type (max v u)}
  {V W : Rep.{max v u} k G}

/-- An isomorphism of a representation {name}`V` with the free representation on {lean}`α` gives a
basis indexed by {lean}`α` of the $`k[G]`-module of {name}`V` (whose underlying module is
{lean}`V.ρ.asModule`): the basis vector at $`a` corresponds under {lean}`e` to the generator
{forward_lean}`single a (single 1 1)`. -/
noncomputable def asModuleBasisOfIsoFree (e : V ≅ free k G α) :
    Module.Basis α (MonoidAlgebra k G) (toModuleMonoidAlgebra.obj V) :=
  (Representation.freeAsModuleBasis k G α).map
    (toModuleMonoidAlgebra.mapIso e).toLinearEquiv.symm

/-- The basis vector of {lean}`Rep.asModuleBasisOfIsoFree e` at {lean}`a` is the vector of {name}`V`
that {lean}`e` sends to the generator {lean}`single a (single 1 1)`. -/
@[simp]
theorem asModuleEquiv_asModuleBasisOfIsoFree (e : V ≅ free k G α) (a : α) :
    V.ρ.asModuleEquiv (asModuleBasisOfIsoFree e a) = e.inv.hom (single a (.single 1 1)) :=
  (rfl)

/-- The coordinates of a vector in the basis {lean}`Rep.asModuleBasisOfIsoFree e` are its image
under {lean}`e` in the finitely supported functions from $`\alpha` to $`k[G]`. -/
@[simp]
theorem asModuleBasisOfIsoFree_repr (e : V ≅ free k G α) (x : toModuleMonoidAlgebra.obj V) :
    (asModuleBasisOfIsoFree e).repr x = e.hom.hom (V.ρ.asModuleEquiv x) :=
  (rfl)

/-- *The coordinates of the image of a basis vector.* For isomorphisms of {name}`V` and {lean}`W`
with free representations, the $`k[G]`-linear map attached to a morphism $`f : V \longrightarrow W`
sends the basis vector of {lean}`Rep.asModuleBasisOfIsoFree eV` at {lean}`a` to the vector whose
coordinates in {lean}`Rep.asModuleBasisOfIsoFree eW` are the image under {lean}`eW` of the image
under {lean}`f` of the vector corresponding to the generator at {lean}`a`. For a commutative monoid
{lean}`G`, these are the columns of the matrix of that map ({name}`LinearMap.toMatrix_apply`). -/
theorem asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map (eV : V ≅ free k G α)
    (eW : W ≅ free k G β) (f : V ⟶ W) (a : α) :
    (asModuleBasisOfIsoFree eW).repr
        ((toModuleMonoidAlgebra.map f).hom (asModuleBasisOfIsoFree eV a)) =
      eW.hom.hom (f.hom (eV.inv.hom (single a (.single 1 1)))) :=
  (rfl)

end Basis

end Rep
