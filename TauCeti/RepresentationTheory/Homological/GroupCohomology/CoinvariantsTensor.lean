/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import scripts.DocRoles

set_option doc.verso true

/-!
# Duals of tensor coinvariants and group cohomology with coefficients in an internal hom

Let $`A` be a $`k`-linear representation of $`G` and $`N` a $`k`-module. For a representation $`X`,
{name}`Rep.coinvariantsTensorHomLinearEquiv` identifies the $`k`-linear maps
$`(A \otimes X)_G \longrightarrow N` with the morphisms of representations
$`X \longrightarrow \operatorname{Hom}_k(A, N)` into the internal hom, naturally in $`X`.

Applied degreewise to a chain complex $`P` of representations, it identifies the cochain complex
$`\operatorname{Hom}((A \otimes P)_G, N)` with
$`\operatorname{Hom}_G(P, \operatorname{Hom}_k(A, N))`
({forward}`HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso`). When $`P` is a projective
resolution of the trivial representation $`k`, the cohomology of the second complex is group
cohomology, so

$`H^n(G, \operatorname{Hom}_k(A, N)) \cong H^n(\operatorname{Hom}((A \otimes P)_G, N))`

({forward}`Rep.groupCohomologyIhomIso`). The complex $`(A \otimes P)_G` is the one whose homology is
Mathlib's group homology $`H_n(G, A)` ({name}`groupHomologyIso`), so this is the cochain-level form
of the duality between the group homology of $`A` and the group cohomology of
$`\operatorname{Hom}_k(A, N)`. This is how cohomology with local coefficients, computed from twisted
chains of the form $`(A \otimes P)_G`, is compared with group cohomology.

Both identifications commute with change of group: a monoid homomorphism $`f : G \to H`, a
compatible coefficient map $`\varphi` from $`A` to {name}`Rep.res` of $`f` applied to $`B` and an
augmentation-preserving chain map between resolutions induce the same map on cohomology as Mathlib's
{name}`groupCohomology.map`, with precomposition by $`\varphi` on the internal-hom coefficients
({forward}`MonoidHom.groupCohomologyIhomIso_inv_naturality`).

Both identifications are natural in the module $`N` and, contravariantly, in the representation
$`A`. A linear map $`g : N \to N'` over $`k` acts on $`\operatorname{Hom}((A \otimes P)_G, -)` by
postcomposition and on $`H^n(G, \operatorname{Hom}_k(A, -))` through the induced map of internal
homs ({forward}`Rep.groupCohomologyIhomIso_inv_naturality_right`). A morphism
$`f : A \longrightarrow A'` acts on $`\operatorname{Hom}((- \otimes P)_G, N)` by precomposition with
the induced map of coinvariants and on $`H^n(G, \operatorname{Hom}_k(-, N))` through Mathlib's
{name}`CategoryTheory.MonoidalClosed.pre` applied to $`f`, precomposition with $`f`
({forward}`Rep.groupCohomologyIhomIso_inv_naturality_left`).

## Main definitions

* {forward}`HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso`: the isomorphism of cochain
  complexes
  $`\operatorname{Hom}((A \otimes P)_G, N) \cong \operatorname{Hom}_G(P, \operatorname{Hom}_k(A, N))`.
* {forward}`Rep.groupCohomologyIhomIso`:
  $`H^n(G, \operatorname{Hom}_k(A, N)) \cong H^n(\operatorname{Hom}((A \otimes P)_G, N))` for a
  projective resolution $`P` of $`k`.

* {forward}`Rep.inhomogeneousCochainsIhomIso`: the inhomogeneous cochains with coefficients in
  $`\operatorname{Hom}_k(A, N)` identify with the $`N`-valued dual of the tensor coinvariants of the
  bar complex.

## Main results

* {forward}`HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_right`,
  {forward}`HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_left`: the
  isomorphism of cochain complexes is natural in the module and in the representation.
* {forward}`Rep.inhomogeneousCochainsIhomIso_hom_f_apply` evaluates the cochain comparison on
  inhomogeneous chains, and {forward}`Rep.inhomogeneousCochainsIhomIso_homologyMap_hom` identifies
  its induced map on cohomology.
* {forward}`Rep.groupCohomologyIhomIso_inv_naturality_right`,
  {forward}`Rep.groupCohomologyIhomIso_inv_naturality_left`: so is the identification of group
  cohomology.
* {forward}`MonoidHom.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality`: change of group
  commutes with the cochain isomorphism.
* {forward}`MonoidHom.groupCohomologyIhomIso_inv_naturality` and
  {forward}`MonoidHom.groupCohomologyIhomIso_hom_naturality`: naturality of the cohomology
  comparison.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section III.2 and
  Proposition VI.7.1; Chapter III, §8 for change of group.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace HomologicalComplex

variable {α : Type*} [AddRightCancelSemigroup α] [One α] (A : Rep.{u} k G)
  (P : ChainComplex (Rep.{u} k G) α) (N : Type u) [AddCommGroup N] [Module k N]

/-- *Duals of tensor coinvariants of a complex*: for a chain complex {lean}`P` of representations of
{lean}`G`, a representation {lean}`A` and a {lean}`k`-module {lean}`N`, the cochain complex
$`\operatorname{Hom}((A \otimes P)_G, N)` is isomorphic to the complex
$`\operatorname{Hom}_G(P, \operatorname{Hom}_k(A, N))` of morphisms into the internal hom, by
{name}`Rep.coinvariantsTensorHomLinearEquiv` in each degree. -/
def coinvariantsTensorObjLinearYonedaObjIso :
    (P.coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N) ≅
      P.linearYonedaObj k ((Rep.ihom A).obj (Rep.trivial k G N)) :=
  Hom.isoOfComponents (fun i ↦ (Rep.coinvariantsTensorHomLinearEquiv A N (P.X i)).toModuleIso)
    fun i j _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦
      (Rep.coinvariantsTensorHomLinearEquiv_comp (P.d j i) f).symm

/-- The isomorphism is {name}`Rep.coinvariantsTensorHomLinearEquiv` in each degree. -/
@[simp]
theorem coinvariantsTensorObjLinearYonedaObjIso_hom_f_apply (i : α)
    (f : ((P.coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N)).X i) :
    dsimp% only [ChainComplex.linearYonedaObj_X, Functor.mapHomologicalComplex_obj_X,
      Functor.postcompose₂_obj_obj_obj_obj, MonoidalCategory.curriedTensor_obj_obj,
      linearYoneda_obj_obj_carrier]
    (P.coinvariantsTensorObjLinearYonedaObjIso A N).hom.f i f =
      Rep.coinvariantsTensorHomLinearEquiv A N (P.X i) f :=
  (rfl)

/-- The inverse isomorphism is the inverse of {name}`Rep.coinvariantsTensorHomLinearEquiv` in each
degree. -/
@[simp]
theorem coinvariantsTensorObjLinearYonedaObjIso_inv_f_apply (i : α)
    (φ : (P.linearYonedaObj k ((Rep.ihom A).obj (Rep.trivial k G N))).X i) :
    dsimp% only [ChainComplex.linearYonedaObj_X, Functor.mapHomologicalComplex_obj_X,
      Functor.postcompose₂_obj_obj_obj_obj, MonoidalCategory.curriedTensor_obj_obj,
      linearYoneda_obj_obj_carrier]
    (P.coinvariantsTensorObjLinearYonedaObjIso A N).inv.f i φ =
      (Rep.coinvariantsTensorHomLinearEquiv A N (P.X i)).symm φ :=
  (rfl)

/-- *The isomorphism is natural in the module*: postcomposition with a linear map
{lean}`g : N →ₗ[k] N'` on $`\operatorname{Hom}((A \otimes P)_G, -)` corresponds to postcomposition
with the induced map $`\operatorname{Hom}_k(A, N) \longrightarrow \operatorname{Hom}_k(A, N')` on
$`\operatorname{Hom}_G(P, -)`. -/
@[reassoc]
theorem coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_right {N' : Type u}
    [AddCommGroup N'] [Module k N'] (g : N →ₗ[k] N') :
    (P.coinvariantsTensorObj A).linearYonedaObjMap k (ModuleCat.ofHom g) ≫
        (P.coinvariantsTensorObjLinearYonedaObjIso A N').hom =
      (P.coinvariantsTensorObjLinearYonedaObjIso A N).hom ≫ P.linearYonedaObjMap k
        ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) := by
  ext i : 1
  refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
  -- In degree `i` both sides send `f` to the morphism corresponding to `f ≫ g`. The coefficient
  -- maps are postcomposition (`linearYonedaObjMap_f_hom_apply`), but `simp` cannot use this on
  -- the composite, whose components are typed in different presentations of the cochain modules.
  exact (congrArg ((P.coinvariantsTensorObjLinearYonedaObjIso A N').hom.f i).hom
      ((P.coinvariantsTensorObj A).linearYonedaObjMap_f_hom_apply k (ModuleCat.ofHom g) i f)).trans
    ((Rep.coinvariantsTensorHomLinearEquiv_comp_ofHom f g).trans
      (P.linearYonedaObjMap_f_hom_apply k _ i _).symm)

/-- *The isomorphism is natural in the coefficient representation*: precomposition with the map
$`(A \otimes P)_G \longrightarrow (A' \otimes P)_G` induced by $`f : A \longrightarrow A'` on
$`\operatorname{Hom}(-, N)` corresponds to postcomposition with the map
$`\operatorname{Hom}_k(A', N) \longrightarrow \operatorname{Hom}_k(A, N)` given by precomposition
with {lean}`f`. -/
@[reassoc]
theorem coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_left {A' : Rep.{u} k G}
    (f : A ⟶ A') :
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
        ((NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k G).map f) _).app P).op ≫
        (P.coinvariantsTensorObjLinearYonedaObjIso A N).hom =
      (P.coinvariantsTensorObjLinearYonedaObjIso A' N).hom ≫
        P.linearYonedaObjMap k ((MonoidalClosed.pre f).app (Rep.trivial k G N)) := by
  ext i : 1
  refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
  -- In degree `i` both sides send `φ` to the morphism corresponding to the precomposition of `φ`
  -- with the map induced by `f`; as above, the component maps are applied through `congrArg`.
  exact (congrArg ((P.coinvariantsTensorObjLinearYonedaObjIso A N).hom.f i).hom
      (TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply (k := k) (ModuleCat.of k N)
        ((NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k G).map f) _).app P).op i
          φ)).trans
    ((Rep.coinvariantsTensorHomLinearEquiv_coinvariantsTensor_map_app_comp f φ).trans
      (P.linearYonedaObjMap_f_hom_apply k _ i _).symm)

end HomologicalComplex

namespace Rep

variable (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- *Group cohomology with coefficients in an internal hom, from tensor coinvariants*: for a
projective resolution {lean}`P` of the trivial representation {lean}`k`, a representation {lean}`A`
and a {lean}`k`-module {lean}`N`, the group cohomology $`H^n(G, \operatorname{Hom}_k(A, N))` is the
cohomology of the cochain complex $`\operatorname{Hom}((A \otimes P)_G, N)` dual to the complex
computing the group homology of {lean}`A`. -/
def groupCohomologyIhomIso (n : ℕ) (P : ProjectiveResolution (Rep.trivial k G k)) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n ≅
      ((P.complex.coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N)).homology n :=
  groupCohomologyIso _ n P ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (P.complex.coinvariantsTensorObjLinearYonedaObjIso A N).symm

/-- The inverse of {name}`Rep.groupCohomologyIhomIso` is the cohomology of the comparison of cochain
complexes followed by the inverse of {name}`groupCohomologyIso`. -/
theorem groupCohomologyIhomIso_inv (n : ℕ) (P : ProjectiveResolution (Rep.trivial k G k)) :
    (groupCohomologyIhomIso A N n P).inv =
      HomologicalComplex.homologyMap (P.complex.coinvariantsTensorObjLinearYonedaObjIso A N).hom n ≫
        (groupCohomologyIso _ n P).inv :=
  (rfl)

/-- Identify inhomogeneous cochains with coefficients in $`\operatorname{Hom}_k(A, N)` with the
linear dual of the bar complex tensored with {lean}`A` and taken modulo coinvariants, with values in
{lean}`N`. -/
def inhomogeneousCochainsIhomIso :
    groupCohomology.inhomogeneousCochains ((Rep.ihom A).obj (Rep.trivial k G N)) ≅
      ((barComplex k G).coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N) :=
  groupCohomology.inhomogeneousCochainsIso _ ≪≫
    ((barComplex k G).coinvariantsTensorObjLinearYonedaObjIso A N).symm

/-- The cochain comparison evaluated on an inhomogeneous chain sums the values of the
cochain at the tuples of the chain, applied to their coefficients. -/
theorem inhomogeneousCochainsIhomIso_hom_f_apply (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N)) (c : (Fin n → G) →₀ A) :
    ConcreteCategory.hom (X := ((barComplex k G).coinvariantsTensorObj A).X n)
        (Y := ModuleCat.of k N) ((A.inhomogeneousCochainsIhomIso N).hom.f n κ)
        ((groupHomology.inhomogeneousChainsIso A).hom.f n c) =
      c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) := by
  let ℓ : (Fin n → G) → A →ₗ[k] N := κ
  let f : ((barComplex k G).coinvariantsTensorObj A).X n ⟶ ModuleCat.of k N :=
    (A.inhomogeneousCochainsIhomIso N).hom.f n κ
  have he : f.hom.comp ((groupHomology.inhomogeneousChainsIso A).hom.f n).hom =
      Finsupp.lsum k ℓ := by
    refine Finsupp.lhom_ext fun g a ↦ ?_
    let basisElt : (barComplex k G).X n := Finsupp.single g (MonoidAlgebra.single 1 1)
    have hchain : (groupHomology.inhomogeneousChainsIso A).hom.f n (Finsupp.single g a) =
        coinvariantsTensorMk A ((barComplex k G).X n) a basisElt :=
      finsuppToCoinvariantsTensorFree_single g a
    have hcochain :
        ((groupCohomology.inhomogeneousCochainsIso
          ((Rep.ihom A).obj (Rep.trivial k G N))).hom.f n κ).hom basisElt = κ g := by
      -- The bar cochain comparison extends a function from the free generators equivariantly.
      exact (Representation.freeLift_single_single _ g (1 : G) (1 : k) κ).trans
        (by rw [one_smul, map_one, one_apply_eq_self])
    simp only [LinearMap.comp_apply, Finsupp.lsum_single]
    rw [hchain]
    -- The component of the composite is the inverse tensor-coinvariants adjunction.
    have hf : f = (Rep.coinvariantsTensorHomLinearEquiv A N ((barComplex k G).X n)).symm
        ((groupCohomology.inhomogeneousCochainsIso
          ((Rep.ihom A).obj (Rep.trivial k G N))).hom.f n κ) := by
      simp only [f, inhomogeneousCochainsIhomIso, Iso.trans_hom, Iso.symm_hom,
        HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
      exact HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso_inv_f_apply
        A (barComplex k G) N n _
    rw [hf, Rep.coinvariantsTensorHomLinearEquiv_symm_apply_coinvariantsTensorMk, hcochain]
  exact LinearMap.congr_fun he c

/-- On cohomology the inhomogeneous cochain comparison gives the internal-hom comparison
for the bar resolution. -/
theorem inhomogeneousCochainsIhomIso_homologyMap_hom (n : ℕ) :
    HomologicalComplex.homologyMap (A.inhomogeneousCochainsIhomIso N).hom n =
      (groupCohomologyIhomIso A N n (barResolution k G)).hom := by
  apply (Iso.inv_eq_inv (HomologicalComplex.homologyMapIso
    (A.inhomogeneousCochainsIhomIso N) n) _).1
  rw [groupCohomologyIhomIso_inv, groupCohomologyIso_barResolution_inv]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- *Group cohomology with coefficients in an internal hom is natural in the module*: for a linear
map {lean}`g : N →ₗ[k] N'`, the inverses of the identifications {name}`Rep.groupCohomologyIhomIso`
carry the map on the cohomology of $`\operatorname{Hom}((A \otimes P)_G, -)` given by
postcomposition with {lean}`g` to Mathlib's map {name}`groupCohomology.map` applied to
{name}`MonoidHom.id` of $`G` induced by
$`\operatorname{Hom}_k(A, N) \longrightarrow \operatorname{Hom}_k(A, N')`. -/
@[reassoc]
theorem groupCohomologyIhomIso_inv_naturality_right {N' : Type u} [AddCommGroup N'] [Module k N']
    (g : N →ₗ[k] N') (n : ℕ) (P : ProjectiveResolution (Rep.trivial k G k)) :
    HomologicalComplex.homologyMap
        ((P.complex.coinvariantsTensorObj A).linearYonedaObjMap k (ModuleCat.ofHom g)) n ≫
        (groupCohomologyIhomIso A N' n P).inv =
      (groupCohomologyIhomIso A N n P).inv ≫ groupCohomology.map (MonoidHom.id G)
        ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n := by
  rw [groupCohomologyIhomIso_inv, groupCohomologyIhomIso_inv,
    ← HomologicalComplex.homologyMap_comp_assoc,
    HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_right,
    HomologicalComplex.homologyMap_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (TauCeti.Rep.groupCohomologyIso_inv_naturality _ P n)

/-- *Group cohomology with coefficients in an internal hom is natural in the coefficient
representation*: for a morphism $`f : A \longrightarrow A'`, the inverses of the identifications
{name}`Rep.groupCohomologyIhomIso` carry the map on the cohomology of $`\operatorname{Hom}(-, N)`
given by precomposition with $`(A \otimes P)_G \longrightarrow (A' \otimes P)_G` to Mathlib's map
{name}`groupCohomology.map` applied to {name}`MonoidHom.id` of $`G` induced by the precomposition
map $`\operatorname{Hom}_k(A', N) \longrightarrow \operatorname{Hom}_k(A, N)`. -/
@[reassoc]
theorem groupCohomologyIhomIso_inv_naturality_left {A' : Rep.{u} k G} (f : A ⟶ A') (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k
        (ModuleCat.of k N)).map ((NatTrans.mapHomologicalComplex
          ((Rep.coinvariantsTensor k G).map f) _).app P.complex).op) n ≫
        (groupCohomologyIhomIso A N n P).inv =
      (groupCohomologyIhomIso A' N n P).inv ≫ groupCohomology.map (MonoidHom.id G)
        ((MonoidalClosed.pre f).app (Rep.trivial k G N)) n := by
  rw [groupCohomologyIhomIso_inv, groupCohomologyIhomIso_inv]
  -- The source of the precomposition map is `(linearYonedaFunctor k N).obj (op _)`, which is
  -- `linearYonedaObj` only by unfolding, so the two squares are pasted in term mode.
  exact (HomologicalComplex.homologyMap_comp_assoc _ _ n _).symm.trans <|
    (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n ≫ _)
      (HomologicalComplex.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality_left A P.complex N
        f)).trans <| (HomologicalComplex.homologyMap_comp_assoc _ _ n _).trans
        (congrArg (_ ≫ ·) (TauCeti.Rep.groupCohomologyIso_inv_naturality _ P n))

end Rep

namespace MonoidHom

variable {H : Type u} [Group H]
  {A : Rep.{u} k G} {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ res f B)
  (N : Type u) [AddCommGroup N] [Module k N]

variable {P : ChainComplex (Rep.{u} k G) ℕ} {Q : ChainComplex (Rep.{u} k H) ℕ}
  (α : P ⟶ ((resFunctor f).mapHomologicalComplex _).obj Q)

/-- The isomorphism from dual tensor coinvariants to morphisms into the internal hom commutes
with the cochain maps induced by change of group. -/
@[reassoc]
theorem coinvariantsTensorObjLinearYonedaObjIso_hom_naturality :
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
        (f.coinvariantsTensorChainMap φ α).op ≫
        (P.coinvariantsTensorObjLinearYonedaObjIso A N).hom =
      (Q.coinvariantsTensorObjLinearYonedaObjIso B N).hom ≫
        f.linearYonedaObjMap (f.ihomTrivialPrecomp N φ) α := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun ℓ ↦ ?_
  -- The functor presents its values as morphism complexes; use its evaluation lemma
  -- before comparing with the degreewise adjunction.
  exact (congrArg (coinvariantsTensorHomLinearEquiv A N (P.X n))
    (TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k (ModuleCat.of k N)
      (f.coinvariantsTensorChainMap φ α).op n ℓ)).trans <|
    (congrArg (fun v ↦ coinvariantsTensorHomLinearEquiv A N (P.X n) (v ≫ ℓ))
      (f.coinvariantsTensorChainMap_f φ α n)).trans <|
    (f.coinvariantsTensorHomLinearEquiv_naturality φ N (α.f n) ℓ).trans
      (f.linearYonedaObjMap_f_apply (f.ihomTrivialPrecomp N φ) α n
        (coinvariantsTensorHomLinearEquiv B N (Q.X n) ℓ)).symm

variable (P₀ : ProjectiveResolution (Rep.trivial k G k))
  (Q₀ : ProjectiveResolution (Rep.trivial k H k))
  (α₀ : P₀.complex ⟶ ((resFunctor f).mapHomologicalComplex _).obj Q₀.complex)
  (hα : α₀.f 0 ≫ (resFunctor f).map (Q₀.π.f 0) = P₀.π.f 0)

include hα in
/-- The comparison of the cohomology of dual tensor coinvariants with group cohomology is
natural under any group homomorphism and any compatible map of coefficient representations.
Only preservation of the augmentation is required of the chain map between resolutions. -/
@[reassoc]
theorem groupCohomologyIhomIso_inv_naturality (n : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
          (f.coinvariantsTensorChainMap φ α₀).op) n ≫
        (Rep.groupCohomologyIhomIso A N n P₀).inv =
      (Rep.groupCohomologyIhomIso B N n Q₀).inv ≫
        groupCohomology.map f (f.ihomTrivialPrecomp N φ) n := by
  let t : (Q₀.complex.coinvariantsTensorObj B).linearYonedaObj k (ModuleCat.of k N) ⟶
      (P₀.complex.coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N) :=
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
      (f.coinvariantsTensorChainMap φ α₀).op
  let sA := (P₀.complex.coinvariantsTensorObjLinearYonedaObjIso A N).hom
  let sB := (Q₀.complex.coinvariantsTensorObjLinearYonedaObjIso B N).hom
  let c := f.linearYonedaObjMap (f.ihomTrivialPrecomp N φ) α₀
  have h : CommSq t sB sA c :=
    ⟨f.coinvariantsTensorObjLinearYonedaObjIso_hom_naturality φ N α₀⟩
  have h' := (HomologicalComplex.homologyFunctor _ _ n).map_commSq h
  have h'' : CommSq (HomologicalComplex.homologyMap c n)
      (groupCohomologyIso _ n Q₀).inv (groupCohomologyIso _ n P₀).inv
      (groupCohomology.map f (f.ihomTrivialPrecomp N φ) n) :=
    ⟨f.groupCohomologyIso_inv_naturality (f.ihomTrivialPrecomp N φ) P₀ Q₀ α₀ hα n⟩
  exact (h'.vert_comp h'').w

include hα in
/-- The forward comparison from group cohomology to the cohomology of dual tensor coinvariants
also commutes with change of group. -/
@[reassoc]
theorem groupCohomologyIhomIso_hom_naturality (n : ℕ) :
    groupCohomology.map f (f.ihomTrivialPrecomp N φ) n ≫
        (Rep.groupCohomologyIhomIso A N n P₀).hom =
      (Rep.groupCohomologyIhomIso B N n Q₀).hom ≫
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
            (f.coinvariantsTensorChainMap φ α₀).op) n :=
  (CommSq.horiz_inv (f := (Rep.groupCohomologyIhomIso B N n Q₀).symm)
    (i := (Rep.groupCohomologyIhomIso A N n P₀).symm)
    ⟨(f.groupCohomologyIhomIso_inv_naturality φ N P₀ Q₀ α₀ hα n).symm⟩).w.symm

end MonoidHom
