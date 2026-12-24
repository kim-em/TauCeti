/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat-valued projective presentations of functors to abelian groups

Every functor $`M` from $`C` to {name}`AddCommGrpCat` admits an epimorphism
$`\coprod_i \mathbb{Z}[h_{c_i}] \to M` from a coproduct of free abelian functors on corepresentable
functors {name (full := CategoryTheory.uliftCoyoneda)}`uliftCoyoneda`
({forward}`CategoryTheory.Abelian.exists_epi_coproduct_free_uliftCoyoneda`). Together with coproduct
preservation of whiskering by {name}`AddCommGrpCat.free`, this yields both:

* {forward}`CategoryTheory.Abelian.exists_free_coproduct_uliftCoyoneda_shortExact`: a short exact
  sequence $`0 \to K \to \mathbb{Z}[\coprod_i h_{c_i}] \to M \to 0`;
* {forward}`CategoryTheory.Abelian.exists_flat_projective_shortExact`: a short exact sequence
  $`0 \to K \to P \to M \to 0` with $`P` projective and both $`P` and $`K` having flat values.

## References

* grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  files src/Lib/General/Algebra/LongExactSequences.lean (the source's acyclic cover lemma) and
  src/Lib/Cohomology/TorsionTheories.lean (the flat-kernel step of
  the source's tensor-class existence lemma). Adapted and generalized from these declarations.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

/-- Every functor {lean}`M : C ⥤ AddCommGrpCat.{max u v w}` admits an epimorphism from a coproduct
of free abelian functors on corepresentable functors {name}`uliftCoyoneda`. -/
lemma exists_epi_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C)
      (p : (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙
        AddCommGrpCat.free) ⟶ M), Epi p := by
  let ι := Σ A : C, M.obj A
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op i.fst)
  let e (i : ι) : (R i).CorepresentableBy i.fst :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))
  let p : (∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free) ⟶ M :=
    Sigma.desc fun i ↦ ((e i).freeHomAddEquiv M).symm i.snd
  have (c : C) : Epi (p.app c) := (AddCommGrpCat.epi_iff_surjective _).mpr fun x ↦ by
    let i : ι := ⟨c, x⟩
    -- The generator of the identity `c ⟶ c` in the summand indexed by `i` maps to `x`.
    -- The `show` exposes the free functor value as a `FreeAddCommGroup` so the coproduct
    -- injection accepts its generator without unfolding at `implicit` transparency.
    refine ⟨(Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i).app c
      (show (R i ⋙ AddCommGrpCat.free).obj c from FreeAddCommGroup.of ((e i).homEquiv (𝟙 c))),
      ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc,
      (e i).freeHomAddEquiv_symm_apply_app_of, Equiv.symm_apply_apply, M.map_id,
      AddCommGrpCat.id_apply]
  exact ⟨ι, Sigma.fst, p, NatTrans.epi_of_epi_app p⟩

/-- Every functor {lean}`M : C ⥤ AddCommGrpCat.{max u v w}` fits into a short exact sequence
$`0 \to K \to \mathbb{Z}[\coprod_i h_{c_i}] \to M \to 0` from the free abelian functor on a
coproduct of corepresentable functors {name}`uliftCoyoneda`. -/
theorem exists_free_coproduct_uliftCoyoneda_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C) (S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})),
      S.ShortExact ∧ S.X₃ = M ∧
        S.X₂ = (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
          AddCommGrpCat.free := by
  obtain ⟨ι, c, pCoprod, hpCoprod⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let iso := PreservesCoproduct.iso
    ((Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
      AddCommGrpCat.free) R
  let p : (∐ R) ⋙ AddCommGrpCat.free ⟶ M := iso.hom ≫ pCoprod
  have : Epi p := epi_comp _ _
  exact ⟨ι, c, ShortComplex.kernelSequence p, TauCeti.kernelSequence_shortExact p, rfl, rfl⟩

/-- Every functor {lean}`M : C ⥤ AddCommGrpCat` fits into a short exact sequence
$`0 \to K \to P \to M \to 0` with $`P` projective and both $`P` and $`K` flat-valued. -/
lemma exists_flat_projective_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (K P : C ⥤ AddCommGrpCat.{max u v w}) (f : K ⟶ P) (p : P ⟶ M) (hfp : f ≫ p = 0),
      (ShortComplex.mk f p hfp).ShortExact ∧ Projective P ∧ P.HasFlatValues ∧ K.HasFlatValues := by
  obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let W := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  let P : C ⥤ AddCommGrpCat.{max u v w} := ∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free
  have hfree_flat : (W.obj (∐ R)).HasFlatValues := ⟨fun c ↦
    Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp ((∐ R).obj c)).toIntLinearEquiv⟩
  have hP_flat : P.HasFlatValues :=
    Functor.HasFlatValues.of_mono (PreservesCoproduct.iso W R).inv
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    TauCeti.kernelSequence_shortExact p,
    inferInstance, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end CategoryTheory.Abelian
