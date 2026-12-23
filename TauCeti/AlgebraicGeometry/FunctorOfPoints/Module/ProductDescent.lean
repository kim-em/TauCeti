/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Pi
import TauCeti.CategoryTheory.Sites.Descent.Disjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of modules along finite product decompositions

Let $`\pi_i : C \longrightarrow B_i` be a finite family of maps of commutative $`R`-algebras
exhibiting $`C` as the product $`\prod_i B_i`, that is with {forward_lean}`C → ∀ i, Bᵢ` bijective.
In the affine test category $`\operatorname{CommAlgCat}(R)^{\mathrm{op}}` the arrows
$`\operatorname{Spec} B_i \longrightarrow \operatorname{Spec} C` decompose $`\operatorname{Spec} C`
into disjoint open and closed pieces. This file proves that the module pseudofunctor
$`\operatorname{moduleFamily}(R)` has effective descent along such a family: $`C`-modules are
equivalent to descent data along it
({forward}`TauCeti.CommAlgCat.moduleFamily_isStackFor_ofArrows_of_bijective`).

Each $`\pi_i` is surjective, so $`\operatorname{Spec} B_i \longrightarrow \operatorname{Spec} C` is
a monomorphism, and an algebra receiving compatible maps from $`B_i` and $`B_j` for $`i \ne j` is
the zero ring, over which all modules are zero. Descent data along the family are therefore just
families of $`B_i`-modules
({name}`CategoryTheory.Pseudofunctor.isEquivalence_toDescentData_of_isEquivalence_pi'`), and
$`C`-modules are such families ({name}`ModuleCat.isEquivalence_pi'ExtendScalars`).

The empty family is the case of the zero algebra, covered by the empty family in the Zariski and
fpqc topologies. Together with effective descent along a single faithfully flat map
({name (scope := "TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FaithfullyFlatDescent")}`TauCeti.CommAlgCat.moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat`),
this gives descent along a finite family $`A \longrightarrow B_i` with $`A \to \prod_i B_i`
faithfully flat, which factors as $`A \longrightarrow \prod_i B_i` followed by the projections; see
{module -checked}`TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FpqcStack`.

## Main declarations

* {forward}`TauCeti.CommAlgCat.moduleFamily_isStackFor_ofArrows_of_bijective`: effective descent of
  modules along a finite product decomposition.

## References

* The Stacks Project, Proposition 35.5.2 (Tag 023T), descent of quasi-coherent modules.
-/

public section

universe w u

open CategoryTheory Opposite

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Effective descent of modules along a finite product decomposition, for families indexed by
{lean}`Fin n`. -/
private lemma moduleFamily_isEquivalence_toDescentData_of_bijective_fin {n : ℕ}
    {C : CommAlgCat.{u} R} {B : Fin n → CommAlgCat.{u} R} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom)) :
    ((moduleFamily R).toDescentData fun i ↦ (π i).op).IsEquivalence := by
  have hsurj (i : Fin n) : Function.Surjective (π i) :=
    (Function.surjective_eval i).comp hπ.2
  have (i : Fin n) : Mono (π i).op :=
    have := ConcreteCategory.epi_of_surjective (π i) (hsurj i)
    inferInstance
  have : (Functor.pi' fun i ↦
      ((moduleFamily R).map (π i).op.op.toLoc).toFunctor).IsEquivalence := by
    simp only [moduleFamily_map, Functor.toCatHom_toFunctor]
    exact ModuleCat.isEquivalence_pi'ExtendScalars hπ
  refine Pseudofunctor.isEquivalence_toDescentData_of_isEquivalence_pi'
    (fun i j hij Y a b hab M N ↦ ?_)
  -- The algebra `Y` receives maps from `Bᵢ` and `Bⱼ` agreeing on `C`. The element of `C` with
  -- components `Pi.single i 1` goes to `1` through `Bᵢ` and to `0` through `Bⱼ`, so `Y` is zero.
  classical
  obtain ⟨c, hc⟩ := hπ.2 (Pi.single i 1)
  have hab' := congrArg (fun g ↦ g.unop c) hab
  simp only [unop_comp, Quiver.Hom.unop_op, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply] at hab'
  have hci : π i c = 1 := (congrFun hc i).trans (Pi.single_eq_same i 1)
  have hcj : π j c = 0 := (congrFun hc j).trans (Pi.single_eq_of_ne' hij 1)
  rw [hci, hcj, map_one, map_zero] at hab'
  have : Subsingleton Y.unop := subsingleton_of_zero_eq_one hab'.symm
  -- `N` lies in `(moduleFamily R).obj`, which is `ModuleCat Y.unop` by `moduleFamily_obj`.
  let N' : ModuleCat.{u} Y.unop := N
  have : Subsingleton N' := Module.subsingleton Y.unop N'
  exact ⟨(ModuleCat.isZero_of_subsingleton N').eq_of_tgt⟩

/-- *Descent of modules along a finite product decomposition.* If $`\pi_i : C \longrightarrow B_i`
is a finite family of algebra maps with {forward_lean}`C → ∀ i, Bᵢ` bijective, then the module
pseudofunctor has effective descent along the arrows
$`\operatorname{Spec} B_i \longrightarrow \operatorname{Spec} C` of the affine test category:
{lean}`C`-modules are equivalent to descent data along the family. -/
theorem moduleFamily_isStackFor_ofArrows_of_bijective {ι : Type w} [Finite ι]
    {C : CommAlgCat.{u} R} {B : ι → CommAlgCat.{u} R} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom)) :
    (moduleFamily R).IsStackFor (Presieve.ofArrows (fun i ↦ op (B i)) fun i ↦ (π i).op) := by
  -- Reindex the family by `Fin n`; the presieve does not change.
  let e := Finite.equivFin ι
  rw [← Presieve.ofArrows_comp_eq_of_surjective _ e.symm.surjective,
    Pseudofunctor.isStackFor_ofArrows_iff]
  exact moduleFamily_isEquivalence_toDescentData_of_bijective_fin (fun k ↦ π (e.symm k))
    ((Equiv.piCongrLeft' (fun i ↦ B i) e).bijective.comp hπ)

end TauCeti.CommAlgCat
