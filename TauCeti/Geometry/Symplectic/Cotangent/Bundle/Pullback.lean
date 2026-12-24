/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
public import TauCeti.Topology.VectorBundle.SphereBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism of the codisc bundle pulled back along a map

Let $`M` be a Riemannian manifold of dimension $`n`, with unit codisc bundle $`D\cdot M` and unit
cosphere bundle $`S\cdot M` ({name}`TauCeti.CotangentBundle.codiscPair`), and let $`f : Z \to M` be
a continuous map from an arbitrary space. The pullback of $`(D\cdot M, S\cdot M)` to $`Z`,

$`(f\cdot D\cdot M, f\cdot S\cdot M) = (\{(z, \xi) \mid \xi \in D^*_{f(z)} M\}, \{(z, \xi) \mid \xi \in S^*_{f(z)} M\})`,

is the disc-sphere pair of the pullback $`f\cdot T\cdot M` of the cotangent bundle for the
pulled-back norm of covectors ({forward}`TauCeti.CotangentBundle.pullbackCodiscPair`). Its points
are pairs of a point of $`Z` and a covector at its image, so it is the fibre product of $`f` with
the pair $`(D\cdot M, S\cdot M)` over $`M`; it maps to $`(D\cdot M, S\cdot M)` by forgetting the
point of $`Z` ({forward}`TauCeti.CotangentBundle.pullbackCodiscPairMap`). This file computes its
relative homology: for a Thom class $`u` of $`T\cdot M`, for instance the Thom class of an
orientation of $`M`, the pulled-back Thom class gives

$`H_{p+n}(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)`

over every commutative ring $`K`
({forward}`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso`), compatibly with the Thom
isomorphism $`H_{p+n}(D\cdot M, S\cdot M; K) \cong H_p(M; K)` of
{name}`TauCeti.CotangentBundle.codiscPairSingularHomologyIso` under the push-forwards along
$`f\cdot D\cdot M \to D\cdot M` and $`f`
({forward}`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso_hom_comp_map`). It holds
for every manifold over a ring with $`2 = 0`
({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero)}`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero`,
in the namespace {name}`TauCeti.CotangentBundle`) and for every oriented manifold over every ring
({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation)}`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation`,
in the same namespace).

## Coefficients in the DG local system of a map

In the cotangent criterion of Barraud, Damian, Humilière and Oancea (their Proposition 5.9) the
shriek map of the projection $`\pi : D\cdot Q \to Q` of a closed manifold is the Thom isomorphism
$`\pi_! : H_*(Q; \mathcal{F}) \cong H_{*+n}(D\cdot Q, S\cdot Q; \pi^*\mathcal{F})` with coefficients
in a DG local system $`\mathcal{F}` on $`Q`. For the DG local system $`\mathcal{F} = C_*(F')` of a
map $`f : Z \to Q` ({name}`TauCeti.fibrationLocalSystem`), Brown's theorem over a path-connected
base ({name}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`)
identifies the source with the homology of $`Z`. Composed with the Thom isomorphism of this file, it
identifies the homology of $`Q` with coefficients in $`C_*(F')`, computed by any Brown model, with
the relative homology of $`(f\cdot D\cdot Q, f\cdot S\cdot Q)` shifted down by $`n`
({forward}`TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair`). This is the target of
$`\pi_!` read on the total space of $`f` pulled back to $`D\cdot Q`; the identification of the DG
homology of the pair $`(D\cdot Q, S\cdot Q)` with coefficients in $`\pi^*C_*(F')` with this relative
homology is not made here.

## Main definitions

* {forward}`TauCeti.CotangentBundle.pullbackCodiscPair`: the pair
  $`(f\cdot D\cdot M, f\cdot S\cdot M)`.
* {forward}`TauCeti.CotangentBundle.pullbackCodiscPairMap`: its map to $`(D\cdot M, S\cdot M)`.
* {forward}`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso`:
  $`H_m(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)` from a Thom class of $`T\cdot M`, for
  $`n + p = m`.
* {forward}`TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair`: the homology of $`M`
  with coefficients in the DG local system of $`f`, in degree $`p`, is
  $`H_{p+n}(f\cdot D\cdot M, f\cdot S\cdot M; K)`.

## Main results

* {forward}`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso_hom_comp_map`:
  compatibility with the Thom isomorphism of $`(D\cdot M, S\cdot M)`.
* {forward}`TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair_inv`: the inverse of
  {forward (full := TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair)}`fibrationHomologyIsoPullbackCodiscPair`
  is the pulled-back Thom isomorphism followed by Brown's identification.
* {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero)}`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero`,
  {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation)}`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation`,
  in the namespace {name}`TauCeti.CotangentBundle`: the isomorphism in characteristic two and for
  oriented manifolds.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5 (Proposition 5.9 and its proof).
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module
open scoped Manifold

universe u

namespace TauCeti

namespace CotangentBundle

section Pair

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  {Z : Type u} [TopologicalSpace Z]

variable (I) in
/-- The pair $`(f\cdot D\cdot M, f\cdot S\cdot M)` of the pullbacks of the unit codisc and cosphere
bundles of a Riemannian manifold along a continuous map $`f : Z \to M`: the disc-sphere pair of the
pullback $`f\cdot T\cdot M` of the cotangent bundle for the pulled-back norm of covectors. -/
abbrev pullbackCodiscPair (f : C(Z, M)) : TopPair.{u} :=
  gaugeDiscSpherePair ((fun z : CotangentBundle I M ↦ ‖z.snd‖) ∘
    Pullback.lift (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f)

variable (I) in
/-- The map $`(f\cdot D\cdot M, f\cdot S\cdot M) \longrightarrow (D\cdot M, S\cdot M)` forgetting
the point of {lean}`Z`: the map of disc-sphere pairs of the pulled-back norm of covectors, followed
by the identification of $`(D\cdot M, S\cdot M)` with the disc-sphere pair of the norm. -/
def pullbackCodiscPairMap (f : C(Z, M)) : pullbackCodiscPair I f ⟶ codiscPair I M :=
  pullbackGaugeDiscSpherePairMap (fun z : CotangentBundle I M ↦ ‖z.snd‖) f ≫
    eqToHom (codiscPair_eq_gaugeDiscSpherePair I M).symm

@[simp]
theorem pullbackCodiscPairMap_fst_apply (f : C(Z, M))
    (v : (pullbackCodiscPair I f).fst) :
    (TopPair.Hom.fst (pullbackCodiscPairMap I f) v).val = Pullback.lift f v.val := by
  simp only [pullbackCodiscPairMap, TopPair.Hom.fst_comp, MorphismProperty.Comma.eqToHom_right,
    TopCat.hom_comp, ContinuousMap.comp_apply]
  exact (coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_symm_apply _).trans
    (pullbackGaugeDiscSpherePairMap_fst_apply f v)

@[simp]
theorem pullbackCodiscPairMap_snd_apply (f : C(Z, M))
    (v : (pullbackCodiscPair I f).snd) :
    (TopPair.Hom.snd (pullbackCodiscPairMap I f) v).val = Pullback.lift f v.val :=
  (congrArg Subtype.val (TopPair.Hom.w_apply (pullbackCodiscPairMap I f) v)).trans
    (pullbackCodiscPairMap_fst_apply f _)

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- The map $`(f\cdot D\cdot M, f\cdot S\cdot M) \longrightarrow (D\cdot M, S\cdot M)` followed by
the inclusion into the Thom pair of $`T\cdot M` is the inclusion into the Thom pair of
$`f\cdot T\cdot M` followed by the map of Thom pairs of the pullback. -/
@[reassoc]
theorem pullbackCodiscPairMap_comp_codiscPairMap (f : C(Z, M)) :
    pullbackCodiscPairMap I f ≫ codiscPairMap I M =
      gaugeDiscSpherePairMap ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f) ≫
        pullbackThomPairMap (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f := by
  rw [pullbackCodiscPairMap, codiscPairMap_eq_eqToHom_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap isFiberGauge_norm_snd f

variable (I) in
/-- *The Thom isomorphism of the codisc bundle pulled back along a map.* For a continuous map
$`f : Z \to M` to a Riemannian manifold of dimension $`n` and a Thom class {lean}`u` of the
cotangent bundle with coefficients in a commutative ring {lean}`K`, the relative homology of
$`(f\cdot D\cdot M, f\cdot S\cdot M)` is the homology of {lean}`Z` shifted by $`n`:
$`H_m(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)` for $`n + p = m`. It is the Thom
isomorphism of the disc-sphere pair of $`f\cdot T\cdot M` for the pullback of {lean}`u`. -/
def pullbackCodiscPairSingularHomologyIso (f : C(Z, M)) (K : Type u) [CommRing K] (p m : ℕ)
    (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) m ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj (TopCat.of Z) :=
  gaugeDiscSpherePairSingularHomologyIso
    ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f) p m
    (by rw [ContinuousLinearMap.dual_finrank_eq, h]) _ (hu.pullback f)

/-- The pulled-back Thom isomorphism of the codisc bundle is the inclusion into the Thom pair of
$`f\cdot T\cdot M` followed by the homology Thom map $`x \mapsto \pi_*(x \frown f^*u)` of the
pulled-back Thom class. -/
@[simp]
theorem pullbackCodiscPairSingularHomologyIso_hom (f : C(Z, M)) (K : Type u) [CommRing K]
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom =
      TopPair.singularHomologyMap
          (gaugeDiscSpherePairMap ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f))
          (ModuleCat.of K K) m ≫
        homologyThomMap (E →L[ℝ] ℝ) ((⇑f) *ᵖ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
          (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)) p m
          (by rw [ContinuousLinearMap.dual_finrank_eq, h])
          (TopPair.singularCohomologyMap
            (pullbackThomPairMap (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f) _ u) :=
  gaugeDiscSpherePairSingularHomologyIso_hom _ _ _ _ _ _

/-- *The pulled-back Thom isomorphism is compatible with the Thom isomorphism of the codisc bundle.*
For $`f : Z \to M`, the Thom isomorphism $`H_m(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)`
followed by $`f_*` is the push-forward along
$`(f\cdot D\cdot M, f\cdot S\cdot M) \longrightarrow (D\cdot M, S\cdot M)` followed by the Thom
isomorphism $`H_m(D\cdot M, S\cdot M; K) \cong H_p(M; K)`. -/
@[reassoc]
theorem pullbackCodiscPairSingularHomologyIso_hom_comp_map (f : C(Z, M)) (K : Type u) [CommRing K]
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).map
          (TopCat.ofHom f) =
      TopPair.singularHomologyMap (pullbackCodiscPairMap I f) (ModuleCat.of K K) m ≫
        (codiscPairSingularHomologyIso I M K p m h u hu).hom := by
  rw [pullbackCodiscPairSingularHomologyIso,
    gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback isFiberGauge_norm_snd f p m _ u hu]
  simp [pullbackCodiscPairMap, codiscPairMap_eq_eqToHom_comp, TopPair.singularHomologyMap_comp]

/-- *The pulled-back Thom isomorphism in characteristic two.* For a continuous map $`f : Z \to M` to
a Riemannian manifold of dimension $`n`, orientable or not, and a commutative ring {lean}`K` in
which $`2 = 0`, such as {lean}`ZMod 2`,
$`H_{p+n}(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)` in every degree {lean}`p`. -/
theorem nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero
    (f : C(Z, M)) (K : Type u) [CommRing K] (h2 : (2 : K) = 0) (p : ℕ) :
    Nonempty ((pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of Z)) :=
  let ⟨u, hu⟩ := exists_isThomClass_of_two_eq_zero
    (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K h2
  ⟨pullbackCodiscPairSingularHomologyIso I f K p _ rfl u hu⟩

/-- *The pulled-back Thom isomorphism of an oriented manifold.* For a continuous map $`f : Z \to M`
to an oriented Riemannian manifold of dimension $`n` and every commutative ring {lean}`K`,
$`\mathbb{Z}` included, $`H_{p+n}(f\cdot D\cdot M, f\cdot S\cdot M; K) \cong H_p(Z; K)` in every
degree {lean}`p`. -/
theorem nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type u) ι) (f : C(Z, M)) (K : Type u)
    [CommRing K] (p : ℕ) :
    Nonempty ((pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of Z)) :=
  let ⟨u, hu⟩ := (orientation I hι o).exists_isThomClass
    (by rw [ContinuousLinearMap.dual_finrank_eq, hι]) K
  ⟨pullbackCodiscPairSingularHomologyIso I f K p _ rfl u hu⟩

end Pair

section Brown

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] [PathConnectedSpace M]
  {Z : Type} [TopologicalSpace Z] {b : M} {H' : Type*} {K : Type} [CommRing K] {P : Type}
  {ind : P → ℤ}

/-- *The homology with the coefficients of a map is the relative homology of the pulled-back codisc
pair.* Let {lean}`M` be a path-connected Riemannian manifold of dimension $`n`, $`f : Z \to M` a
continuous map, {lean}`u` a Thom class of $`T\cdot M` with coefficients in a commutative ring
{lean}`K`, and {lean}`N` a Brown model of the chains on the based path space of {lean}`M` at
{lean}`b` ({name}`TauCeti.BrownModel`). The homology in degree $`-p` of the twisted complex of
{lean}`N` with coefficients in the DG local system $`C_*(F'_b)` of {lean}`f`, the homology of
{lean}`M` with these coefficients, is the relative homology of $`(f\cdot D\cdot M, f\cdot S\cdot M)`
in degree $`p + n`: Brown's theorem ({name}`TauCeti.BrownModel.fibrationHomologyIso`) identifies it
with the cubical, hence singular, homology of {lean}`Z`, and the pulled-back Thom isomorphism with
the relative homology of $`(f\cdot D\cdot M, f\cdot S\cdot M)`. -/
def fibrationHomologyIsoPullbackCodiscPair (N : BrownModel M b H' K P ind) (f : C(Z, M))
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (N.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber f b) (MooreLoopSpace M b)
          K)).homology (-p) ≅
      (pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) m :=
  N.fibrationHomologyIso f p ≪≫ (singularCubicalHomologyIso K (TopCat.of Z) p).symm ≪≫
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).symm

/-- The inverse of the identification of the homology with the coefficients of {lean}`f` with the
relative homology of $`(f\cdot D\cdot M, f\cdot S\cdot M)` is the pulled-back Thom isomorphism onto
the singular homology of {lean}`Z`, followed by the comparison with cubical homology and the inverse
of Brown's isomorphism. -/
@[simp]
theorem fibrationHomologyIsoPullbackCodiscPair_inv (N : BrownModel M b H' K P ind) (f : C(Z, M))
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (fibrationHomologyIsoPullbackCodiscPair N f p m h u hu).inv =
      (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom ≫
        (singularCubicalHomologyIso K (TopCat.of Z) p).hom ≫ (N.fibrationHomologyIso f p).inv := by
  rfl

end Brown

end CotangentBundle

end TauCeti
