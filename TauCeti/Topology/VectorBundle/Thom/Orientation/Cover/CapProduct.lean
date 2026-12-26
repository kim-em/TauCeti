/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The descended Thom map on chains lifted from the orientation cover

Let $`E \to B` be a real vector bundle of rank $`r`, $`B'` its orientation double cover, $`E'` the
pull-back of $`E` to $`B'` and $`q : (E', E'_0) \longrightarrow (E, E_0)` the map of Thom pairs. For
a commutative ring $`k` and a relative cocycle $`\varphi` of degree $`r` of $`(E', E'_0)` which the
deck involution negates, descending the equivariant cap product with $`\varphi` through coinvariants
of the deck involution gives the chain map
$`\operatorname{thomPairTwistedChainMap} : C(E, E_0; k) \longrightarrow C(B; o(E) \otimes k)[r]`.
When the class of $`\varphi` is a Thom class of $`E'`, this chain map induces the Thom isomorphism
with coefficients in $`k` twisted by the orientation system,
$`H_{p+r}(E, E_0; k) \cong H_p(B; o(E) \otimes k)`. This file computes the chain map, for every such
$`\varphi`, on the chains which come from the orientation cover: pushing a relative chain of
$`(E', E'_0)` forward along $`q` and applying
{name}`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap` is capping with $`\varphi` and
pushing forward to $`B'` ({name}`TopPair.pushforwardCapChainMap`), followed by the chain map
$`C(B'; k) \longrightarrow C(B; o(E) \otimes k)` which reads a simplex $`\tau` of $`B'` as the
simplex $`p \circ \tau` of $`B` with the coefficient of $`o(E)` taking the value $`1` at the
orientation $`\tau(0)` ({name}`TauCeti.VectorBundleOrientationCover.coverSignChainMap`):

$`\operatorname{thomPairTwistedChainMap}(\varphi, q_*(x)) = \Lambda(p_{0*}(x \frown \varphi))`

({forward}`TauCeti.VectorBundleOrientationCover.singularChainComplexMap_comp_thomPairTwistedChainMap`),
with the sign $`(-1)^{r s}` in degree $`r + s` built into {name}`TopPair.pushforwardCapChainMap`.
Every simplex of $`E` lifts to $`E'`, so this describes the descended Thom map by a formula in terms
of $`\varphi` alone. This formula is the descended side of a comparison with the cap product with a
Thom class with coefficients in the orientation system; that comparison is not made here.

The chain map {name}`TauCeti.VectorBundleOrientationCover.coverSignChainMap`, in
{module}`TauCeti.Topology.VectorBundle.Orientation.Cover.SignRepresentation`, is on the sign
coinvariants of the chains of $`B'` the identification
$`(k_{\mathrm{sign}} \otimes C(B'; k))_{\mathbb{Z}^\times} \cong C(B; o(E))` of
{name}`TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted`, read on
the class of $`1 \otimes c`
({name (full := TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one)}`coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one`);
the proof here follows {name}`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap` step by
step on generators down to that identification.

## Main results

* {forward}`TauCeti.VectorBundleOrientationCover.singularChainComplexMap_comp_thomPairTwistedChainMap`:
  on chains lifted from the orientation cover, the descended chain-level Thom map is capping with
  $`\varphi` upstairs followed by {name}`TauCeti.VectorBundleOrientationCover.coverSignChainMap`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press (2002), Section 3.H.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory Simplicial TauCeti.LocalCoefficientSystem

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type w) [CommRing k]

/-- On the sign coinvariants of the chains of the orientation cover, written with the trivial
representation and the sign character as in {name}`thomPairTwistedChainMap`, the class of
$`1 \otimes (1 \otimes c)` goes to the image of {lean}`c` under {name}`coverSignChainMap`. -/
private theorem coinvariantsTensorSingularChainsRepIsoTwisted_trivial_sign_mk (s : ℕ)
    (c : ((singularChains k).obj (TopCat.of (VectorBundleOrientationCover F E ι))).X s) :
    (((Functor.mapHomologicalComplexCompIso
          (Rep.tensorLeftCompCoinvariantsTensorObjIso (Rep.trivial k (ULift.{w} ℤˣ) k)
            (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign.{w} k)))) _).app
          (singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ)) ≪≫
        (isQuotientCoveringMap_proj hι).ulift.coinvariantsTensorSingularChainsRepIsoTwisted
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection) k
          (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
            Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))).hom.f s ≫
      (twistedChainComplexCoefficientIso
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k)).hom.f s).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k)
          ((1 : k) ⊗ₜ[k] c)) =
      ((coverSignChainMap F E ι hι k).f s).hom c := by
  rw [← coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one]
  simp only [Iso.trans_hom, twistedChainComplexCoefficientIso_hom]
  -- `erw`: the composite of local systems is stated between objects of the functor category that
  -- match the intermediate local system only up to unfolding `Functor.mapIso`
  erw [Iso.trans_hom]
  rw [twistedChainComplexCoefficientMap_comp, Functor.mapIso_hom,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map]
  rw [← HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [← IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_assoc]
  have hV : (IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted
      (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι).ulift k
      (Rep.of (Representation.ofDistribMulAction k (ULift.{w} ℤˣ) k))).hom ≫
        twistedChainComplexCoefficientMap (associatedLocalSystemSignIso hι k).hom =
      (coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom :=
    (coinvariantsTensorSingularChainsRepIsoTwisted_hom hι k).symm
  rw [hV]
  rw [HomologicalComplex.comp_f]
  -- `erw`: the remaining composite is between complexes whose objects agree only after unfolding
  -- `Functor.mapHomologicalComplex` of the tensor functor
  erw [HomologicalComplex.comp_f]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  congr 1
  -- unfold the unitor, associator and sign identification on `1 ⊗ (1 ⊗ c)`; a terminal `simp`
  -- leaves the tensor of carriers in a form that neither `rTensor_apply` nor `rfl` closes
  simp only [Iso.app_hom, Functor.mapHomologicalComplexCompIso_hom_app_f,
    NatTrans.mapHomologicalComplex_app_f,
    Rep.tensorLeftCompCoinvariantsTensorObjIso_hom_app]
  simp only [Functor.mapHomologicalComplex_obj_X, Functor.postcompose₂_obj_obj_obj_obj,
    curriedTensor_obj_obj, Rep.coinvariantsFunctor_obj_carrier, Rep.tensor_V, Rep.tensor_ρ,
    Iso.trans_hom, Rep.mkIso_hom, Functor.map_comp, NatTrans.comp_app,
    Functor.postcompose₂_obj_obj_map_app, curriedTensor_map_app, leftUnitor_whiskerRight,
    Category.assoc, ModuleCat.hom_comp, Rep.tensorUnit_V, Rep.tensorUnit_ρ,
    Rep.coinvariantsFunctor_map_hom, Rep.hom_whiskerRight, ConcreteCategory.hom_ofHom,
    Rep.hom_hom_leftUnitor, Representation.Coinvariants.map_comp, Rep.hom_hom_associator,
    Functor.comp_obj, Rep.hom_inv_associator, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.map_mk, Representation.Equiv.coe_toIntertwiningMap,
    Representation.IntertwiningMap.comp_apply, Representation.Equiv.apply_symm_apply,
    Representation.TensorProduct.lid_apply, one_smul]
  -- `erw`: `rTensor_apply` is stated for the tensor product of the carriers of the
  -- representations, which the goal reaches only through the carrier of `Rep.tensor`
  erw [Representation.IntertwiningMap.rTensor_apply]
  -- the identification of the sign representations is the identity of `k`; `erw` as above
  erw [Representation.ofLinearCharacterEquivOfDistribMulAction_apply]
  -- `rfl`: this is `Rep.coinvariantsTensorMk_apply`, which cannot be stated here since `1` lies in
  -- the carrier of `Rep.ofDistribMulAction`, which has no `OfNat` instance
  rfl

-- The actions of `ℤˣ` on the Thom pair of the orientation cover, lifted from the deck involution,
-- and their continuity: the instances through which `thomPairTwistedChainMap` is defined.
attribute [local instance] instMulActionUnitsIntThomPairFst instMulActionUnitsIntThomPairSnd
  instContinuousConstSMulUnitsIntThomPairFst instContinuousConstSMulUnitsIntThomPairSnd

/-- The identification of the coinvariant relative chains of $`(E', E'_0)` with the relative chains
of $`(E, E_0)` sends the class of $`1 \otimes \sigma`, for a simplex {lean}`σ` of $`E'`, to the
image of $`q \circ \sigma` in the relative chains of $`(E, E_0)` with coefficients in the local
system of the trivial representation. -/
private theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_singularChainsRepπ
    (m : ℕ)
    (σ : (TopCat.toSSet.obj
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst) _⦋m⦌) :
    (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.coinvariantsTensorSingularChainsRepIsoTwisted k
          (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
          (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift
          (fun _ ↦ thomPair_map_smul _) (Rep.trivial k (ULift.{w} ℤˣ) k)).hom.f m).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k)
          ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            |>.singularChainsRepπ k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f m).hom
              (simplexChain σ 1))) =
      (((thomPair F E).twistedChainComplexCoefficientMap
          ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
            |>.associatedLocalSystemTrivialIso k k).inv).f m).hom
        ((((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).inv.f m).hom
          ((((thomPair F E).singularChainComplexπ (ModuleCat.of k k)).f m).hom
            (((TopPair.toSSetPair.obj (thomPair F E)).right.ιChainComplex
              (R := ModuleCat.of k k)
              ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom
              1))) := by
  -- the relative identification is the absolute one read through the quotient maps
  have h := congrArg (fun f ↦ (f.f m).hom (Rep.coinvariantsTensorMk
      (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k) (simplexChain σ 1)))
    (TopPair.singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) k
      (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
      (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift
      (fun _ ↦ thomPair_map_smul _) (Rep.trivial k (ULift.{w} ℤˣ) k))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- `erw`: in `h` the chains of `E'` in degree `m` are `(singularChainsRep k _ _).X m`, only
  -- definitionally the `Rep.of (singularChainsRepresentation _ _ _ m)` of the lemma
  erw [IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk] at h
  refine (Eq.trans ?_ h).trans ?_
  · -- the tensor-coinvariants functor acts on the class of `1 ⊗ σ` through the second factor
    exact congrArg _ (Rep.coinvariantsTensor_obj_map_coinvariantsTensorMk _ _ _ _).symm
  · have hc := congrArg (fun g ↦ g.hom (1 : k))
      ((thomPair F E).ιChainComplex_singularChainComplexπ_f_twistedChainComplexConstantIso_inv_f
        (ModuleCat.of k k) m
        ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [hc]
    have hπ := congrArg (fun g ↦ g.hom
        ((ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) m
                ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom
                  (1 : k)))
      (TopPair.twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f (thomPair F E)
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
            |>.associatedLocalSystemTrivialIso k k).inv m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    -- the right side is the left side of `hπ` once the composite is applied
    refine Eq.trans ?_ hπ.symm
    -- `erw`: the coefficient `1` lies in `k`, which is only definitionally the fibre of the
    -- constant system at the initial vertex of `q ∘ σ`
    erw [twistedChainComplexCoefficientMap_f_ι_apply]
    congr 2
    exact (IsQuotientCoveringMap.associatedLocalSystemTrivialIso_inv_app_apply _ k k
      (initialSheet σ) 1).symm

omit [FiniteDimensional ℝ F] [Fintype ι] in
/-- Forgetting the action, the equivariant cap product with {lean}`φ` on the image of a simplex
{lean}`σ` of $`E'` is $`1 \otimes x` for the pushed-forward cap product $`x` of {lean}`σ` with
{lean}`φ`. -/
private theorem extendXIso_hom_singularChainsRepCap_f_singularChainsRepπ (s : ℕ)
    {φ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ)
    (σ : (TopCat.toSSet.obj
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst)
        _⦋s + finrank ℝ F⦌) :
    ((((tensorLeft (Rep.of (Representation.ofLinearCharacter
      (uliftIntUnitsSign k)))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
        (ULift.{w} ℤˣ))).extendXIso (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
          (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepCap
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
        (fun _ ↦ thomPair_map_smul _)).f (s + finrank ℝ F)).hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepπ
        k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f (s + finrank ℝ F)).hom
          (simplexChain σ 1))) =
      (1 : k) ⊗ₜ[k] ((HomologicalComplex.extendXIso
        ((TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
          (ModuleCat.of k k)) (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
            (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom
        ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          |>.pushforwardCapChainMap
          (thomPairProj F _) (ModuleCat.of k k) (finrank ℝ F)
          ((TopPair.singularCochainComplex
            (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles (finrank ℝ F) φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ φ)).f (s + finrank ℝ F)).hom
          ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            |>.singularChainComplexπ
            (ModuleCat.of k k)).f (s + finrank ℝ F)).hom (simplexChain σ 1)))) := by
  -- forgetting the action, the equivariant cap product is the pushed-forward cap product
  have hF := congrArg (fun g ↦ (g.f (s + finrank ℝ F)).hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepπ k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f
          (s + finrank ℝ F)).hom (simplexChain σ 1)))
    (TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
      (fun _ ↦ thomPair_map_smul _))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    singularChainsRepTwistExtendForget₂Iso_hom_f] at hF
  -- forgetting the action, the relative chains are the relative singular chains
  have hπ := congrArg (fun g ↦ (g.f (s + finrank ℝ F)).hom (simplexChain σ (1 : k)))
    (TopPair.map_singularChainsRepπ_singularChainsRepForget₂Iso_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) k
      (G := ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp] at hπ
  -- `erw`: the composite in `hπ` passes through the chains of `TopPair.fst`, only definitionally
  -- the chains of the total space of the Thom pair, and likewise for its use in `hF`
  erw [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f, Category.id_comp] at hπ
  erw [hπ] at hF
  rw [singularChainsRepTwistForget₂Iso_hom_f] at hF
  have hz := congrArg (HomologicalComplex.extendXIso
    ((TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
      (ModuleCat.of k k)) (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
        (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom hF
  rw [ModuleCat.hom_inv_apply] at hz
  refine (TensorProduct.lid k _).injective ?_
  -- `erw`: the carrier of the tensor product of representations is only definitionally the
  -- tensor product `k ⊗[k] C(B'; k)` of `TensorProduct.lid`
  erw [TensorProduct.lid_tmul, one_smul]
  exact hz

variable (F E) in
/-- *The chain-level Thom map on chains lifted from the orientation cover.* For a semi-invariant
cocycle {lean}`φ` of $`(E', E'_0)`, pushing the relative chains of $`(E', E'_0)` forward to
$`(E, E_0)` and applying {name}`thomPairTwistedChainMap` is capping with {lean}`φ`, pushing forward
to the orientation cover $`B'` ({name}`TopPair.pushforwardCapChainMap`), and reading a simplex
$`\tau` of $`B'` as $`p \circ \tau` with the coefficient of $`o(E)` taking the value $`1` at the
initial orientation of $`\tau` ({name}`coverSignChainMap`). -/
theorem singularChainComplexMap_comp_thomPairTwistedChainMap
    {φ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ) :
    TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k) ≫
        thomPairTwistedChainMap F E hι k hφ =
      TopPair.pushforwardCapChainMap
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          (thomPairProj F _) (ModuleCat.of k k) (finrank ℝ F)
          ((TopPair.singularCochainComplex
            (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles (finrank ℝ F) φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ φ) ≫
        HomologicalComplex.extendMap (coverSignChainMap F E ι hι k)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  ext m : 1
  rcases lt_or_ge m (finrank ℝ F) with hm | hm
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ hm).eq_of_tgt _ _
  obtain ⟨s, rfl⟩ : ∃ s, m = s + finrank ℝ F := ⟨m - finrank ℝ F, by omega⟩
  have : Epi (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      |>.singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F)) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      ((TopPair.toSSetPair.obj _).shortExact_chainComplexShortComplex (ModuleCat.of k k))
        (s + finrank ℝ F)).epi_g
  rw [← cancel_epi (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      |>.singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F))]
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hq := congrArg (fun g ↦ g.hom (1 : k))
    (TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f
      (coverThomPairMap F E ι) (ModuleCat.of k k) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hq
  rw [hq, thomPairTwistedChainMap_def]
  -- `erw`: the implicit arguments of `coinvariantsTwistedChainMap` in the unfolded
  -- `thomPairTwistedChainMap` agree with those of the lemma only up to unfolding instances
  erw [TopPair.coinvariantsTwistedChainMap_def]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [TopPair.twistedChainComplexCoefficientIso_inv]
  rw [← coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_singularChainsRepπ hι k _ σ]
  -- `erw`: the inverse and forward components of the relative identification meet only after
  -- unfolding `twistedChainComplexCoefficientIso` to `HomologicalComplex.Hom.isoApp`
  erw [ModuleCat.inv_hom_apply (HomologicalComplex.Hom.isoApp _ _)]
  rw [HomologicalComplex.mapExtendIso_hom_f _ _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply]
  congr 1
  rw [Functor.mapHomologicalComplex_map_f, Rep.coinvariantsTensor_obj_map_coinvariantsTensorMk,
    Rep.coinvariantsTensor_obj_map_coinvariantsTensorMk]
  rw [extendXIso_hom_singularChainsRepCap_f_singularChainsRepπ (F := F) (E := E) k s hφ σ]
  exact coinvariantsTensorSingularChainsRepIsoTwisted_trivial_sign_mk hι k s _

end TauCeti.VectorBundleOrientationCover
