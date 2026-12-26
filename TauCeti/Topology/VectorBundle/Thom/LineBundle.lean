/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Permutation
public import TauCeti.AlgebraicTopology.LocalCoefficient.TransferSequence
public import TauCeti.AlgebraicTopology.Singular.Transfer.CoveringPair
public import TauCeti.Topology.VectorBundle.Orientation.TwistedHomology.Basic
public import TauCeti.Topology.VectorBundle.SphereBundle.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism of a real line bundle in homology

Let $`E \to B` be a real vector bundle of rank one whose fibre norm is continuous on the total
space, for instance a line bundle with a continuous Riemannian metric. Each fibre of its unit sphere
bundle $`S(E)` is a pair of opposite unit vectors, so $`S(E) \to B` is a double cover
({name}`TauCeti.isCoveringMap_sphereBundleProj`), and the unit disc bundle $`D(E)` contracts
radially onto the zero section, so that its projection to $`B` is a homotopy equivalence
({name}`TauCeti.gaugeDiscBundleProjHomotopyEquiv`). The relative homology of $`(D(E), S(E))` is
therefore the homology of $`B` with local coefficients, shifted by one
({name}`TopPair.singularHomologySuccIsoTwistedHomology`), and the disc-sphere pair has the homology
of the Thom pair $`(E, E_0)` ({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`).
This gives the *Thom isomorphism of a line bundle* in homology,

$`H_{n+1}(E, E_0; R) \cong H_n(B; L)`,

in every degree, over any ring $`R` and over an arbitrary base
({forward}`TauCeti.thomPairSingularHomologySuccIsoTwistedHomology`). Here $`L` is any local system
on $`B` with a short exact sequence
$`0 \longrightarrow L \longrightarrow R[S(E)] \longrightarrow R \longrightarrow 0` ending with the
augmentation of the permutation local system $`R[S(E)]` of the double cover, which adds up the
coefficients of the two unit vectors over each point; so $`L` is the kernel of the augmentation. Its
fibre over $`b` is a copy of $`R`, spanned by the difference of the two unit vectors of $`E_b`, and
transport along a loop acts on it by the sign of the loop's action on these two vectors: $`L` is the
orientation local system of $`E`. In degree $`0` the Thom pair has no homology, as it has none below
the rank
({name (scope := "TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion")}`TauCeti.isZero_singularHomology_thomPair`).

The isomorphism is the inverse of the comparison of the disc-sphere pair with the Thom pair,
followed by the isomorphism of the pair $`(D(E), S(E))` over the double cover
({forward}`TauCeti.gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom`),
which lifts the connecting map of the pair: composed with the map
$`H_n(B; L) \longrightarrow H_n(B; R[S(E)]) \cong H_n(S(E))` induced by
$`L \longrightarrow R[S(E)]`, it is that connecting map
({forward}`TauCeti.gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom_comp`).

The canonical such $`L` is the orientation local system $`o(E)`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`), whose fibre over $`b` has the two
orientations of $`E_b` as generators. A unit vector $`v` orients its fibre, and $`-v` gives the
opposite orientation, so the unit sphere bundle maps to the orientation double cover as a map of
double covers over $`B` ({name}`TauCeti.sphereBundleOrientation`). Precomposition with it identifies
$`o(E)` with the sign local system of the involution $`v \mapsto -v` of $`S(E)`
({name}`TauCeti.signLocalSystemIsoSphereBundle`), which is the kernel of the augmentation of
$`R[S(E)]`. This gives the *Thom isomorphism of a line bundle with orientation coefficients*,

$`H_{n+1}(E, E_0; R) \cong H_n(B; o(E))`

({forward}`TauCeti.thomPairSingularHomologySuccIsoOrientationTwistedHomology`). In degree $`1`,
$`H_1(E, E_0; R)` is therefore $`R` over a path-connected base when $`E` is orientable
({forward}`TauCeti.VectorBundleOrientation.thomPairSingularHomologyOneEquiv`), and $`R / 2R` over a
connected, locally path-connected base when it is not
({forward}`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyOneEquivQuotientTwo`). With
integer coefficients a non-orientable line bundle, such as the Möbius line over the circle, has
$`H_1(E, E_0; \mathbb{Z}) \cong \mathbb{Z}/2`, not the $`H_0(B; \mathbb{Z}) \cong \mathbb{Z}` that
constant coefficients would give. This is the relative homology across the level of a critical
submanifold of index one whose negative normal bundle is $`E`.

In characteristic two the twist disappears. If $`R` has characteristic two, such as {lean}`ZMod 2`,
the transfer $`R \longrightarrow R[S(E)]`, which sends $`r` to $`r` times the sum of the two unit
vectors, followed by the augmentation is short exact
({name}`IsCoveringMap.shortExact_permutationLocalSystemTransfer_augmentation`), so $`L` may be taken
constant. This gives the *mod $`2` Thom isomorphism of a line bundle*,
$`H_{n+1}(E, E_0; R) \cong H_n(B; R)`, with constant coefficients, over an arbitrary base and with
no orientation ({forward}`TauCeti.thomPairSingularHomologySuccIsoSingularHomology`). Followed by the
transfer $`H_n(B; R) \longrightarrow H_n(S(E); R)` of the double cover, it is the connecting map of
the disc-sphere pair
({forward}`TauCeti.gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoSingularHomology_hom_comp`).

## Main results

* {forward}`TauCeti.thomPairSingularHomologySuccIsoTwistedHomology`:
  $`H_{n+1}(E, E_0; R) \cong H_n(B; L)` for the kernel $`L` of the augmentation of $`R[S(E)]`.
* {forward}`TauCeti.thomPairSingularHomologySuccIsoOrientationTwistedHomology`:
  $`H_{n+1}(E, E_0; R) \cong H_n(B; o(E))`.
* {forward}`TauCeti.VectorBundleOrientation.thomPairSingularHomologyOneEquiv` and
  {forward}`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyOneEquivQuotientTwo`:
  $`H_1(E, E_0; R)` is $`R` for an oriented and $`R / 2R` for a non-orientable line bundle.
* {forward}`TauCeti.thomPairSingularHomologySuccIsoSingularHomology`:
  $`H_{n+1}(E, E_0; R) \cong H_n(B; R)` for a ring $`R` of characteristic two.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.H (local coefficients and the local system of a
  covering space) and Section 4.D (the Thom isomorphism).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism) and §12 (the orientation double cover).
-/

public section

noncomputable section

open Bundle CategoryTheory

universe u

namespace TauCeti

variable {B : Type u} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type u} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖) (hF : Module.finrank ℝ F = 1)

section LocalSystem

variable {R : Type u} [Ring R] {L : LocalCoefficientSystem.{u, u, u} R (TopCat.of B)}
  {ι : L ⟶ (isCoveringMap_sphereBundleProj F E hnorm hF).permutationLocalSystem
    (p := TopCat.ofHom (sphereBundleProj F E)) R}
  {hι₀ : ι ≫ (isCoveringMap_sphereBundleProj F E hnorm hF).permutationLocalSystemAugmentation
    (p := TopCat.ofHom (sphereBundleProj F E)) R = 0}
  (hι : (ShortComplex.mk ι _ hι₀).ShortExact)

/-- *The Thom isomorphism of a line bundle in homology.* Let $`E \to B` be a real vector bundle of
rank one whose fibre norm is continuous on the total space, and let
$`0 \longrightarrow L \longrightarrow R[S(E)] \longrightarrow R \longrightarrow 0` be a short exact
sequence of local systems on {lean}`B` ending with the augmentation of the permutation local system
of the double cover $`S(E) \to B`. Then $`H_{n+1}(E, E_0; R) \cong H_n(B; L)`. -/
def thomPairSingularHomologySuccIsoTwistedHomology (n : ℕ) :
    (thomPair F E).singularHomology (ModuleCat.of R R) (n + 1) ≅ L.twistedHomology n :=
  haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (isFiberGauge_norm hnorm)
    (ModuleCat.of R R) (n + 1)
  (asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (isFiberGauge_norm hnorm))
      (ModuleCat.of R R) (n + 1))).symm ≪≫
    (gaugeDiscSpherePair fun v : TotalSpace F E ↦ ‖v.snd‖).singularHomologySuccIsoTwistedHomology
      (isCoveringMap_sphereBundleProj F E hnorm hF)
      (TopCat.ofHom (gaugeDiscBundleProjHomotopyEquiv (isFiberGauge_norm hnorm)).toFun)
      (gaugeDiscSpherePair_map_comp_gaugeDiscBundleProjHomotopyEquiv_norm hnorm)
      (gaugeDiscBundleProjHomotopyEquiv (isFiberGauge_norm hnorm)).isWeakHomotopyEquivalence hι n

/-- On the disc-sphere pair, the Thom isomorphism of a line bundle is the isomorphism
$`H_{n+1}(D(E), S(E)) \cong H_n(B; L)` of the pair over the double cover $`S(E) \to B`. -/
@[reassoc]
theorem gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom (n : ℕ) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (isFiberGauge_norm hnorm))
        (ModuleCat.of R R) (n + 1) ≫
        (thomPairSingularHomologySuccIsoTwistedHomology hnorm hF hι n).hom =
      ((gaugeDiscSpherePair fun v : TotalSpace F E ↦ ‖v.snd‖).singularHomologySuccIsoTwistedHomology
        (isCoveringMap_sphereBundleProj F E hnorm hF)
        (TopCat.ofHom (gaugeDiscBundleProjHomotopyEquiv (isFiberGauge_norm hnorm)).toFun)
        (gaugeDiscSpherePair_map_comp_gaugeDiscBundleProjHomotopyEquiv_norm hnorm)
        (gaugeDiscBundleProjHomotopyEquiv (isFiberGauge_norm hnorm)).isWeakHomotopyEquivalence
        hι n).hom := by
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap (isFiberGauge_norm hnorm)
    (ModuleCat.of R R) (n + 1)
  -- The Thom isomorphism is `(asIso M).symm ≪≫ J` for the comparison `M` of the disc-sphere pair
  -- with the Thom pair, whose `hom` is `inv M ≫ J.hom` by definition.
  exact IsIso.hom_inv_id_assoc _ _

/-- The Thom isomorphism of a line bundle, read on the disc-sphere pair and followed by the map
$`H_n(B; L) \longrightarrow H_n(B; R[S(E)]) \cong H_n(S(E))` induced by
$`L \longrightarrow R[S(E)]`, is the connecting map $`H_{n+1}(D(E), S(E)) \longrightarrow H_n(S(E))`
of the disc-sphere pair. -/
@[reassoc]
theorem gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom_comp
    (n : ℕ) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (isFiberGauge_norm hnorm))
        (ModuleCat.of R R) (n + 1) ≫
        (thomPairSingularHomologySuccIsoTwistedHomology hnorm hF hι n).hom ≫
          LocalCoefficientSystem.twistedHomologyCoefficientMap ι n ≫
            ((isCoveringMap_sphereBundleProj F E hnorm hF).singularHomologyPermutationIso
              (p := TopCat.ofHom (sphereBundleProj F E)) R n).inv =
      (gaugeDiscSpherePair fun v : TotalSpace F E ↦ ‖v.snd‖).singularHomologyδ
        (ModuleCat.of R R) (n + 1) n := by
  rw [gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom_assoc]
  exact TopPair.singularHomologySuccIsoTwistedHomology_hom_comp _ _ _ _ _ _ n

section CharTwo

variable (R) [CharP R 2]

/-- *The mod $`2` Thom isomorphism of a line bundle in homology.* Let $`E \to B` be a real vector
bundle of rank one whose fibre norm is continuous on the total space, over an arbitrary base, and
let {lean}`R` be a ring of characteristic two, such as {lean}`ZMod 2`. Then
$`H_{n+1}(E, E_0; R) \cong H_n(B; R)`, with constant coefficients and no orientation. It is the Thom
isomorphism {name}`TauCeti.thomPairSingularHomologySuccIsoTwistedHomology` for the short exact
sequence $`0 \longrightarrow R \longrightarrow R[S(E)] \longrightarrow R \longrightarrow 0` of the
transfer and the augmentation of the double cover $`S(E) \to B`
({name}`IsCoveringMap.shortExact_permutationLocalSystemTransfer_augmentation`). -/
def thomPairSingularHomologySuccIsoSingularHomology (n : ℕ) :
    (thomPair F E).singularHomology (ModuleCat.of R R) (n + 1) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of B) :=
  thomPairSingularHomologySuccIsoTwistedHomology hnorm hF
      (IsCoveringMap.shortExact_permutationLocalSystemTransfer_augmentation
        (p := TopCat.ofHom (sphereBundleProj F E)) (isCoveringMap_sphereBundleProj F E hnorm hF)
        (finite_sphereBundleProj_preimage_singleton F E hF)
        (natCard_sphereBundleProj_preimage_singleton F E hF)) n ≪≫
    LocalCoefficientSystem.twistedHomologyConstantIso (TopCat.of B) (ModuleCat.of R R) n

/-- The mod $`2` Thom isomorphism of a line bundle, read on the disc-sphere pair and followed by the
transfer $`H_n(B; R) \longrightarrow H_n(S(E); R)` of the double cover $`S(E) \to B`, is the
connecting map $`H_{n+1}(D(E), S(E)) \longrightarrow H_n(S(E))` of the disc-sphere pair. -/
@[reassoc]
theorem gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoSingularHomology_hom_comp
    (n : ℕ) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (isFiberGauge_norm hnorm))
        (ModuleCat.of R R) (n + 1) ≫
        (thomPairSingularHomologySuccIsoSingularHomology hnorm hF R n).hom ≫
          HomologicalComplex.homologyMap
            ((isCoveringMap_sphereBundleProj F E hnorm hF).singularTransfer
              (p := TopCat.ofHom (sphereBundleProj F E))
              (finite_sphereBundleProj_preimage_singleton F E hF) (ModuleCat.of R R)) n =
      (gaugeDiscSpherePair fun v : TotalSpace F E ↦ ‖v.snd‖).singularHomologyδ
        (ModuleCat.of R R) (n + 1) n := by
  rw [thomPairSingularHomologySuccIsoSingularHomology, Iso.trans_hom,
    ← IsCoveringMap.transfer_comp_singularHomologyPermutationIso_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom_comp hnorm hF
    _ n

end CharTwo

end LocalSystem

/-! ### The Thom isomorphism with orientation coefficients -/

section Orientation

variable (R : Type u) [Ring R]

/-- The sign local system of the unit sphere bundle of a line bundle is the kernel of the
augmentation of its permutation local system. -/
private theorem shortExact_sphereBundle_signPermutationShortComplex [Nontrivial F] :
    ((isCoveringMap_sphereBundleProj F E hnorm hF).signPermutationShortComplex
      (p := TopCat.ofHom (sphereBundleProj F E)) R (sphereBundleProj_comp_sphereBundleNeg F E)
      (sphereBundleNeg_involutive F E) (finite_sphereBundleProj_preimage_singleton F E hF)
      (sphereBundleNeg_ne_self F E)).ShortExact :=
  (isCoveringMap_sphereBundleProj F E hnorm hF).shortExact_signPermutationShortComplex
    (p := TopCat.ofHom (sphereBundleProj F E)) R (sphereBundleProj_comp_sphereBundleNeg F E)
    (sphereBundleNeg_involutive F E)
    (finite_sphereBundleProj_preimage_singleton F E hF)
    (sphereBundleNeg_ne_self F E)
    (fun _ _ h ↦ eq_or_eq_sphereBundleNeg_of_sphereBundleProj_eq hF h)
    (sphereBundleProj_surjective F E)

/-- *The Thom isomorphism of a line bundle with orientation coefficients.* Let $`E \to B` be a real
vector bundle of rank one whose fibre norm is continuous on the total space, and $`o(E)` its
orientation local system ({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Then
$`H_{n+1}(E, E_0; R) \cong H_n(B; o(E))` for every ring {lean}`R`, over an arbitrary base. This is
{name}`TauCeti.thomPairSingularHomologySuccIsoTwistedHomology` for the short exact sequence
$`0 \longrightarrow o(E) \longrightarrow R[S(E)] \longrightarrow R \longrightarrow 0` of the double
cover $`S(E) \to B`, through the identification of $`o(E)` with the sign local system of $`S(E)`
({name}`TauCeti.signLocalSystemIsoSphereBundle`). -/
def thomPairSingularHomologySuccIsoOrientationTwistedHomology (n : ℕ) :
    (thomPair F E).singularHomology (ModuleCat.of R R) (n + 1) ≅
      (VectorBundleOrientationCover.signLocalSystem F E R
        ((Fintype.card_fin 1).trans hF.symm)).twistedHomology n :=
  haveI : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  thomPairSingularHomologySuccIsoTwistedHomology hnorm hF
      (shortExact_sphereBundle_signPermutationShortComplex hnorm hF R) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (LocalCoefficientSystem.twistedChainComplexCoefficientIso
        (signLocalSystemIsoSphereBundle hnorm hF R).symm)

/-- The Thom isomorphism of a line bundle with orientation coefficients, read on the disc-sphere
pair and followed by the map $`H_n(B; o(E)) \longrightarrow H_n(B; R[S(E)]) \cong H_n(S(E))` induced
by $`o(E) \cong \operatorname{sign} \longrightarrow R[S(E)]`
({name}`TauCeti.signLocalSystemIsoSphereBundle`), is the connecting map
$`H_{n+1}(D(E), S(E)) \longrightarrow H_n(S(E))` of the disc-sphere pair. -/
@[reassoc]
theorem
    gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoOrientationTwistedHomology_hom_comp
    (n : ℕ) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (isFiberGauge_norm hnorm))
        (ModuleCat.of R R) (n + 1) ≫
        (thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R n).hom ≫
          LocalCoefficientSystem.twistedHomologyCoefficientMap
            ((signLocalSystemIsoSphereBundle hnorm hF R).hom ≫
              (isCoveringMap_sphereBundleProj F E hnorm hF).signLocalSystemToPermutation
                (p := TopCat.ofHom (sphereBundleProj F E)) R
                (sphereBundleProj_comp_sphereBundleNeg F E)
                (finite_sphereBundleProj_preimage_singleton F E hF)) n ≫
            ((isCoveringMap_sphereBundleProj F E hnorm hF).singularHomologyPermutationIso
              (p := TopCat.ofHom (sphereBundleProj F E)) R n).inv =
      (gaugeDiscSpherePair fun v : TotalSpace F E ↦ ‖v.snd‖).singularHomologyδ
        (ModuleCat.of R R) (n + 1) n := by
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  -- By definition, the Thom isomorphism is followed by the coefficient change `sign ≅ o(E)`, which
  -- cancels against the coefficient change `o(E) ≅ sign`.
  have h : (thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R n).hom =
      (thomPairSingularHomologySuccIsoTwistedHomology hnorm hF
        (shortExact_sphereBundle_signPermutationShortComplex hnorm hF R) n).hom ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (signLocalSystemIsoSphereBundle hnorm hF R).inv n := by
    refine (Iso.trans_hom _ _).trans (congrArg₂ _ rfl ?_)
    rw [Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
      LocalCoefficientSystem.twistedChainComplexCoefficientIso_hom, Iso.symm_hom]
  rw [h, Category.assoc, ← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc,
    Iso.inv_hom_id_assoc]
  exact gaugeDiscSpherePairMap_comp_thomPairSingularHomologySuccIsoTwistedHomology_hom_comp hnorm hF
    _ n

end Orientation

section OrientationCoefficients

variable {R : Type u} [CommRing R]

/-- *The first homology of the Thom pair of an oriented line bundle.* Over a path-connected base, an
orientation {lean}`o` of a line bundle {lean}`E` identifies $`H_1(E, E_0; R)` with {lean}`R`. -/
def VectorBundleOrientation.thomPairSingularHomologyOneEquiv [PathConnectedSpace B]
    (o : VectorBundleOrientation F E (Fin 1)) (b : B) :
    ((thomPair F E).singularHomology (ModuleCat.of R R) 1 : ModuleCat R) ≃ₗ[R] R :=
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  (thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R 0).toLinearEquiv ≪≫ₗ
    VectorBundleOrientation.twistedHomology₀Equiv _ o b

/-- The identification of $`H_1(E, E_0; R)` with {lean}`R` given by an orientation {lean}`o` is the
Thom isomorphism with orientation coefficients followed by the identification of $`H_0(B; o(E))`
with {lean}`R` given by {lean}`o`. -/
theorem VectorBundleOrientation.thomPairSingularHomologyOneEquiv_apply [PathConnectedSpace B]
    (o : VectorBundleOrientation F E (Fin 1)) (b : B)
    (x : ((thomPair F E).singularHomology (ModuleCat.of R R) 1 : ModuleCat R)) :
    haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
    thomPairSingularHomologyOneEquiv hnorm hF o b x =
      VectorBundleOrientation.twistedHomology₀Equiv ((Fintype.card_fin 1).trans hF.symm) o b
        ((thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R 0).hom x) :=
  (rfl)

/-- *The first homology of the Thom pair of a non-orientable line bundle.* Over a connected, locally
path-connected base, if the line bundle {lean}`E` is not orientable, then
$`H_1(E, E_0; R) \cong H_0(B; o(E)) \cong R / 2R`. With integer coefficients this is
$`\mathbb{Z}/2`, not the group $`H_0(B; \mathbb{Z}) \cong \mathbb{Z}` that constant coefficients
would give. The orientation {lean}`o` of one fibre is only used in the construction. -/
def VectorBundleOrientationCover.thomPairSingularHomologyOneEquivQuotientTwo [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E (Fin 1))) {b : B}
    (o : Orientation ℝ (E b) (Fin 1)) :
    ((thomPair F E).singularHomology (ModuleCat.of R R) 1 : ModuleCat R) ≃ₗ[R]
      R ⧸ Ideal.span {(2 : R)} :=
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  (thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R 0).toLinearEquiv ≪≫ₗ
    VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo _ h o

/-- The identification of $`H_1(E, E_0; R)` with $`R / 2R` for a non-orientable line bundle is the
Thom isomorphism with orientation coefficients followed by the identification of $`H_0(B; o(E))`
with $`R / 2R`. -/
theorem VectorBundleOrientationCover.thomPairSingularHomologyOneEquivQuotientTwo_apply
    [ConnectedSpace B] [LocallyPathConnectedSpace B]
    (h : IsEmpty (VectorBundleOrientation F E (Fin 1))) {b : B} (o : Orientation ℝ (E b) (Fin 1))
    (x : ((thomPair F E).singularHomology (ModuleCat.of R R) 1 : ModuleCat R)) :
    haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
    thomPairSingularHomologyOneEquivQuotientTwo hnorm hF h o x =
      VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo
        ((Fintype.card_fin 1).trans hF.symm) h o
        ((thomPairSingularHomologySuccIsoOrientationTwistedHomology hnorm hF R 0).hom x) :=
  (rfl)

end OrientationCoefficients

end TauCeti
