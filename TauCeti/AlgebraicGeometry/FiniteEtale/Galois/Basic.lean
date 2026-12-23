/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.AlgebraicGeometry.FiniteEtale.GroupScheme
public import TauCeti.CategoryTheory.Action.Cartesian
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Bilinear
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.RingTheory.Etale.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite étale group schemes over a field and Galois groups

Let $`K` be a field and $`\Omega` a separable closure of $`K`. Grothendieck's Galois theory for $`K`
({name}`TauCeti.galoisFiber`, {name}`TauCeti.isEquivalence_galoisFiber`) identifies finite étale
$`K`-algebras with finite sets carrying a continuous action of $`\operatorname{Gal}(\Omega/K)`.
Composed with the anti-equivalence between finite étale algebras and finite étale schemes, it gives
the scheme form of the correspondence ({forward}`TauCeti.FiniteEtaleScheme.galoisEquivalence`):

$`\operatorname{FiniteEtaleScheme}(\operatorname{Spec} K) \simeq \operatorname{ContAction}(\operatorname{FintypeCat}, \operatorname{Gal}(\Omega/K))`,

sending a finite étale $`K`-scheme $`\operatorname{Spec} A` to the finite
$`\operatorname{Gal}(\Omega/K)`-set of $`\Omega`-valued points of $`A`
({forward}`TauCeti.FiniteEtaleScheme.specCompGaloisEquivalenceFunctorIso`).

Both categories are cartesian monoidal: finite étale schemes over $`K` are closed under fibre
products over $`K`, and continuous actions on finite sets are closed under products with the
diagonal action. Like every equivalence of categories,
{forward}`TauCeti.FiniteEtaleScheme.galoisEquivalence` preserves finite products, so it is a
monoidal functor for these structures, braided as well, and it carries group objects to group
objects. The correspondence therefore restricts to an equivalence between group
objects in finite étale $`K`-schemes and group objects in finite continuous
$`\operatorname{Gal}(\Omega/K)`-sets, that is, finite groups on which
$`\operatorname{Gal}(\Omega/K)` acts continuously by group automorphisms
({forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceGrp`), and between their commutative versions
({forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceCommGrp`). Being equivalences of categories,
these also identify the homomorphisms of group objects on the two sides.

A bilinear alternating pairing $`G \otimes G \longrightarrow M` of commutative group objects, in the
sense of {name}`TauCeti.CategoryTheory.IsBilinear` and {name}`TauCeti.CategoryTheory.IsAlternating`
(conditions on points with values in every object), corresponds under the equivalence to a bilinear
alternating pairing of the associated Galois sets, and conversely
({forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceAlternatingPairingEquiv`). For instance, a
Galois-equivariant alternating pairing of a finite Galois module with values in the roots of unity
gives a finite étale group scheme with an alternating pairing.

Group objects in {forward_lean (ns := TauCeti.FiniteEtaleScheme)}`FiniteEtaleScheme S` are the
finite étale group schemes over $`S` ({name}`TauCeti.FiniteEtaleScheme.essImage_mapGrp_ι_iff`, in
{module}`TauCeti.AlgebraicGeometry.FiniteEtale.GroupScheme`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalence`: finite étale $`K`-schemes are equivalent
  to finite continuous $`\operatorname{Gal}(\Omega/K)`-sets.
* {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceGrp`: group objects in finite étale
  $`K`-schemes are equivalent to group objects in finite continuous
  $`\operatorname{Gal}(\Omega/K)`-sets.
* {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceCommGrp`: the same for commutative group
  objects.
* {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceAlternatingPairingEquiv`: bilinear
  alternating pairings of finite étale $`K`-group schemes correspond to bilinear alternating
  pairings of the associated finite Galois sets.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.specCompGaloisEquivalenceFunctorIso`: on spectra, the
  equivalence is the functor of $`\Omega`-valued points with its Galois action.
* {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceGrp_functor_comp_forget` and
  {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalenceCommGrp_functor_comp_forget`: on underlying
  objects, the equivalences of group objects are
  {forward}`TauCeti.FiniteEtaleScheme.galoisEquivalence`.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental (SGA 1)_, Exposé V, §8.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Graduate Texts in Mathematics 66,
  Springer, 1979, §6.4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry FintypeCatDiscrete

universe u

namespace TauCeti

namespace FiniteEtaleScheme

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [IsGalois K Ω]

/-- *Galois theory for finite étale schemes over a field.* For a separable closure {lean}`Ω` of
{lean}`K`, finite étale {lean}`K`-schemes are equivalent to finite sets with a continuous action of
$`\operatorname{Gal}(\Omega/K)`. A finite étale scheme $`\operatorname{Spec} A` goes to the set of
{lean}`Ω`-valued points of $`A` ({forward}`specCompGaloisEquivalenceFunctorIso`). -/
noncomputable def galoisEquivalence :
    FiniteEtaleScheme (Spec (.of K)) ≌ ContAction FintypeCat.{u} Gal(Ω/K) :=
  (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).symm.trans
    (galoisFiber K Ω).asEquivalence

/-- The functor of {lean}`galoisEquivalence K Ω` takes coordinate algebras and then {lean}`Ω`-valued
points. -/
@[simp]
theorem galoisEquivalence_functor :
    (galoisEquivalence K Ω).functor =
      (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙ galoisFiber K Ω :=
  (rfl)

/-- The inverse of {lean}`galoisEquivalence K Ω` inverts the Galois fibre functor and then takes the
spectrum. -/
@[simp]
theorem galoisEquivalence_inverse :
    (galoisEquivalence K Ω).inverse = (galoisFiber K Ω).asEquivalence.inverse ⋙ spec (.of K) := by
  simp only [galoisEquivalence, Equivalence.trans_inverse, Equivalence.symm_inverse,
    finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]

/-- *The Galois set of a spectrum.* For a finite étale {lean}`K`-algebra $`A`,
{lean}`galoisEquivalence K Ω` sends $`\operatorname{Spec} A` to the finite set
$`\operatorname{Hom}_{K\text{-alg}}(A, \Omega)` of {lean}`Ω`-valued points of $`A`, with
$`\operatorname{Gal}(\Omega/K)` acting by postcomposition. -/
noncomputable def specCompGaloisEquivalenceFunctorIso :
    spec (.of K) ⋙ (galoisEquivalence K Ω).functor ≅ galoisFiber K Ω :=
  Functor.isoWhiskerLeft _ (eqToIso (galoisEquivalence_functor K Ω)) ≪≫
    Functor.isoWhiskerRight
      (eqToIso (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor (.of K)).symm) _ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).unitIso.symm
      (galoisFiber K Ω) ≪≫ Functor.leftUnitor _

/-- The component of {name}`specCompGaloisEquivalenceFunctorIso` at {lean}`A` is the Galois fibre
functor applied to the inverse unit of the finite étale anti-equivalence at {lean}`A`, after
identifying {name}`spec` with the forward functor of that anti-equivalence. -/
@[simp]
theorem specCompGaloisEquivalenceFunctorIso_hom_app (A : (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ) :
    (specCompGaloisEquivalenceFunctorIso K Ω).hom.app A =
      eqToHom (by simp) ≫ (galoisFiber K Ω).map
        ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).unitIso.inv.app A) := by
  simp only [specCompGaloisEquivalenceFunctorIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    eqToIso.hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, eqToHom_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.associator_inv_app, Functor.leftUnitor_hom_app, Category.id_comp]
  rw [eqToHom_map, eqToHom_map, eqToHom_trans_assoc]
  exact congrArg _ (Category.comp_id _)

/-- The inverse component of {name}`specCompGaloisEquivalenceFunctorIso` at {lean}`A` is the Galois
fibre functor applied to the unit of the finite étale anti-equivalence at {lean}`A`, after
identifying the forward functor of that anti-equivalence with {name}`spec`. -/
@[simp]
theorem specCompGaloisEquivalenceFunctorIso_inv_app (A : (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ) :
    (specCompGaloisEquivalenceFunctorIso K Ω).inv.app A =
      (galoisFiber K Ω).map
        ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).unitIso.hom.app A) ≫
        eqToHom (by simp) := by
  simp only [specCompGaloisEquivalenceFunctorIso, Iso.trans_inv, Functor.isoWhiskerRight_inv,
    Iso.symm_inv, Category.assoc, eqToIso.inv, Functor.isoWhiskerLeft_inv, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app, eqToHom_app,
    Functor.comp_map, Functor.whiskerLeft_app, Category.id_comp]
  rw [eqToHom_map, eqToHom_map, eqToHom_trans]

/-- The functor of {lean}`galoisEquivalence K Ω` is monoidal for the cartesian monoidal structures,
as it preserves finite products. -/
noncomputable instance : (galoisEquivalence K Ω).functor.Monoidal :=
  .ofChosenFiniteProducts _

/-- The inverse of {lean}`galoisEquivalence K Ω` is monoidal for the cartesian monoidal structures,
as it preserves finite products. -/
noncomputable instance : (galoisEquivalence K Ω).inverse.Monoidal :=
  .ofChosenFiniteProducts _

/-- The functor of {lean}`galoisEquivalence K Ω` is braided. -/
noncomputable instance : (galoisEquivalence K Ω).functor.Braided :=
  .ofChosenFiniteProducts _

/-- The inverse of {lean}`galoisEquivalence K Ω` is braided. -/
noncomputable instance : (galoisEquivalence K Ω).inverse.Braided :=
  .ofChosenFiniteProducts _

/-- *Finite étale group schemes over a field are finite Galois groups.* Group objects in finite
étale {lean}`K`-schemes are equivalent to group objects in finite continuous
$`\operatorname{Gal}(\Omega/K)`-sets, that is, to finite groups on which
$`\operatorname{Gal}(\Omega/K)` acts continuously by group automorphisms. Morphisms on both sides
are homomorphisms of group objects. -/
noncomputable def galoisEquivalenceGrp :
    Grp (FiniteEtaleScheme (Spec (.of K))) ≌ Grp (ContAction FintypeCat.{u} Gal(Ω/K)) :=
  (galoisEquivalence K Ω).mapGrp

/-- On underlying objects, {lean}`galoisEquivalenceGrp K Ω` is {lean}`galoisEquivalence K Ω`. -/
theorem galoisEquivalenceGrp_functor_comp_forget :
    (galoisEquivalenceGrp K Ω).functor ⋙ Grp.forget _ =
      Grp.forget _ ⋙ (galoisEquivalence K Ω).functor :=
  (rfl)

/-- On underlying objects, the inverse of {lean}`galoisEquivalenceGrp K Ω` is the inverse of
{lean}`galoisEquivalence K Ω`. -/
theorem galoisEquivalenceGrp_inverse_comp_forget :
    (galoisEquivalenceGrp K Ω).inverse ⋙ Grp.forget _ =
      Grp.forget _ ⋙ (galoisEquivalence K Ω).inverse :=
  (rfl)

/-- *Finite étale commutative group schemes over a field are finite Galois modules.* Commutative
group objects in finite étale {lean}`K`-schemes are equivalent to commutative group objects in
finite continuous $`\operatorname{Gal}(\Omega/K)`-sets, that is, to finite abelian groups with a
continuous action of $`\operatorname{Gal}(\Omega/K)` by group automorphisms. -/
noncomputable def galoisEquivalenceCommGrp :
    CommGrp (FiniteEtaleScheme (Spec (.of K))) ≌ CommGrp (ContAction FintypeCat.{u} Gal(Ω/K)) :=
  (galoisEquivalence K Ω).mapCommGrp

/-- On underlying objects, {lean}`galoisEquivalenceCommGrp K Ω` is {lean}`galoisEquivalence K Ω`. -/
theorem galoisEquivalenceCommGrp_functor_comp_forget :
    (galoisEquivalenceCommGrp K Ω).functor ⋙ CommGrp.forget _ =
      CommGrp.forget _ ⋙ (galoisEquivalence K Ω).functor :=
  (rfl)

/-- On underlying objects, the inverse of {lean}`galoisEquivalenceCommGrp K Ω` is the inverse of
{lean}`galoisEquivalence K Ω`. -/
theorem galoisEquivalenceCommGrp_inverse_comp_forget :
    (galoisEquivalenceCommGrp K Ω).inverse ⋙ CommGrp.forget _ =
      CommGrp.forget _ ⋙ (galoisEquivalence K Ω).inverse :=
  (rfl)

open TauCeti.CategoryTheory in
open scoped Obj in
/-- *The Galois correspondence transports alternating pairings.* For commutative group objects
{lean}`G` and {lean}`M` of finite étale {lean}`K`-schemes, bilinear alternating pairings
$`G \otimes G \longrightarrow M` correspond to bilinear alternating pairings
$`F G \otimes F G \longrightarrow F M` of the associated finite continuous
$`\operatorname{Gal}(\Omega/K)`-sets, where $`F` = {lean}`(galoisEquivalence K Ω).functor` and
$`F(G)`, with its group structure, is the underlying object of
{lean}`(galoisEquivalenceCommGrp K Ω).functor.obj G`. A pairing $`e` goes to
$`\mu(F, G, G) \gg F(e)`. -/
noncomputable def galoisEquivalenceAlternatingPairingEquiv
    (G M : CommGrp (FiniteEtaleScheme (Spec (.of K)))) :
    {e : G.X ⊗ G.X ⟶ M.X // IsBilinear e ∧ IsAlternating e} ≃
      {e : (galoisEquivalence K Ω).functor.obj G.X ⊗ (galoisEquivalence K Ω).functor.obj G.X ⟶
          (galoisEquivalence K Ω).functor.obj M.X // IsBilinear e ∧ IsAlternating e} :=
  (galoisEquivalence K Ω).fullyFaithfulFunctor.tensorHomEquiv.subtypeEquiv fun _ ↦ by
    rw [Functor.FullyFaithful.tensorHomEquiv_apply, Functor.isBilinear_map_iff,
      Functor.isAlternating_map_iff]

open TauCeti.CategoryTheory in
open scoped Obj in
/-- {lean}`galoisEquivalenceAlternatingPairingEquiv K Ω` sends a pairing {lean}`e` to
$`\mu(F, G, G) \gg F(e)`, for $`F` = {lean}`(galoisEquivalence K Ω).functor`. -/
@[simp]
theorem galoisEquivalenceAlternatingPairingEquiv_apply_coe
    (G M : CommGrp (FiniteEtaleScheme (Spec (.of K))))
    (e : {e : G.X ⊗ G.X ⟶ M.X // IsBilinear e ∧ IsAlternating e}) :
    (galoisEquivalenceAlternatingPairingEquiv K Ω G M e : _ ⟶ _) =
      Functor.LaxMonoidal.μ (galoisEquivalence K Ω).functor G.X G.X ≫
        (galoisEquivalence K Ω).functor.map e.val := by
  simp [galoisEquivalenceAlternatingPairingEquiv]

open TauCeti.CategoryTheory in
open scoped Obj in
/-- The inverse of {lean}`galoisEquivalenceAlternatingPairingEquiv K Ω` sends a pairing {lean}`e` of
Galois sets to the unique morphism $`G \otimes G \longrightarrow M` whose image under
$`F` = {lean}`(galoisEquivalence K Ω).functor` is $`\delta F G G \gg e`. -/
@[simp]
theorem galoisEquivalenceAlternatingPairingEquiv_symm_apply_coe
    (G M : CommGrp (FiniteEtaleScheme (Spec (.of K))))
    (e : {e : (galoisEquivalence K Ω).functor.obj G.X ⊗ (galoisEquivalence K Ω).functor.obj G.X ⟶
          (galoisEquivalence K Ω).functor.obj M.X // IsBilinear e ∧ IsAlternating e}) :
    ((galoisEquivalenceAlternatingPairingEquiv K Ω G M).symm e : G.X ⊗ G.X ⟶ M.X) =
      (galoisEquivalence K Ω).fullyFaithfulFunctor.preimage
        (Functor.OplaxMonoidal.δ (galoisEquivalence K Ω).functor G.X G.X ≫ e.val) := by
  simp [galoisEquivalenceAlternatingPairingEquiv]

end FiniteEtaleScheme

end TauCeti
