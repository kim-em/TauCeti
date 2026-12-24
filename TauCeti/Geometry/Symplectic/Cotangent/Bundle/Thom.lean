/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ConcreteCategory.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.Character
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Orientation
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.SphereBundle.Collar
public import TauCeti.Topology.VectorBundle.Thom.DiscSpherePair
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.UniversalCover
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism of the unit codisc bundle

Let $`M` be a Riemannian manifold of dimension $`n`, with cotangent bundle $`T\cdot M`, unit codisc
bundle $`D\cdot M = \{\lVert p \rVert \le 1\}` and unit cosphere bundle
$`S\cdot M = \{\lVert p \rVert = 1\}` ({name}`TauCeti.CotangentBundle.codiscBundle`,
{name}`TauCeti.CotangentBundle.cosphereBundle`). This file computes the relative homology of the
pair $`(D\cdot M, S\cdot M)` ({forward}`TauCeti.CotangentBundle.codiscPair`): it is the homology of
$`M`, shifted up by $`n`,

$`H_{p+n}(D\cdot M, S\cdot M) \cong H_p(M)`,

with the coefficients twisted by the orientation local system of $`T\cdot M` when $`M` is not
orientable. These are the Thom isomorphisms of the cotangent bundle, read on its unit disc and
sphere bundles. In symplectic topology $`D\cdot M` is the standard Liouville domain with boundary
$`S\cdot M`, and the inverse of this isomorphism is the shriek map $`\pi_!` of the projection
$`D\cdot M \to M`, through which classes of $`M` are compared with classes of domains of $`T\cdot M`
and with the zero-energy part of symplectic homology.

The norm of covectors is a continuous fibre gauge on $`T\cdot M`
({forward}`TauCeti.CotangentBundle.isFiberGauge_norm_snd`), whose disc and sphere bundles are
$`D\cdot M` and $`S\cdot M` ({forward}`TauCeti.CotangentBundle.codiscPair_eq_gaugeDiscSpherePair`).
So the inclusion of $`(D\cdot M, S\cdot M)` into the Thom pair $`(T\cdot M, T\cdot M \setminus 0)`
of the cotangent bundle ({forward}`TauCeti.CotangentBundle.codiscPairMap`) induces isomorphisms on
relative singular homology with any coefficients
({forward}`TauCeti.CotangentBundle.isIso_singularHomologyMap_codiscPairMap`), by radial rescaling
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`). Composing with the Thom
isomorphisms of the vector bundle $`T\cdot M`:

* for a Thom class $`u` of $`T\cdot M` with coefficients in a commutative ring $`K`,
  $`H_m(D\cdot M, S\cdot M; K) \cong H_p(M; K)` for $`n + p = m`, over any base
  ({forward}`TauCeti.CotangentBundle.codiscPairSingularHomologyIso`, the Thom isomorphism of the
  disc-sphere pair of the norm of covectors,
  {name}`TauCeti.gaugeDiscSpherePairSingularHomologyIso`);
* with no orientation, when $`2 = 0` in $`K`, for instance {forward_lean}`K = ZMod 2`
  ({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_of_two_eq_zero)}`nonempty_singularHomology_codiscPair_iso_singularHomology_of_two_eq_zero`,
  in the namespace {name}`TauCeti.CotangentBundle`);
* for an oriented manifold, over every commutative ring, $`\mathbb{Z}` included
  ({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_of_orientation)}`nonempty_singularHomology_codiscPair_iso_singularHomology_of_orientation`,
  in the namespace {name}`TauCeti.CotangentBundle`). The Riesz isomorphisms $`p \mapsto p^\sharp` of
  the metric ({name}`Riemannian.Tensor.rieszDual`) form a continuous bundle isomorphism
  $`T\cdot M \simeq TM` ({name}`TauCeti.CotangentBundle.continuous_rieszDual`), along which an
  orientation of $`M` transports to an orientation of $`T\cdot M`
  ({name}`TauCeti.CotangentBundle.orientation`), and this has a Thom class;
* for every manifold, compact or not, orientable or not, over every commutative ring,
  $`H_{p+n}(D\cdot M, S\cdot M; K) \cong H_p(M; o(T\cdot M) \otimes K)` with coefficients in the
  orientation local system of $`T\cdot M`
  ({forward}`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology`),
  from the twisted Thom isomorphism
  ({name (full := TauCeti.VectorBundleOrientationCover.nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem)}`nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`). The twist cannot be dropped in
  general: for the real projective plane
  $`H_2(\mathbb{R}P^2; o \otimes \mathbb{Z}) \cong \mathbb{Z}`, while
  $`H_2(\mathbb{R}P^2; \mathbb{Z}) = 0`.
* for a path-connected, locally path-connected and semilocally simply connected manifold and every
  local system $`L` of $`K`-modules on $`M`,
  $`H_{p+n}(D\cdot M, S\cdot M; \pi^*L) \cong H_p(M; L \otimes o(T\cdot M))`, with $`\pi^*L` pulled
  back along the projection $`D\cdot M \to M`
  ({forward}`TauCeti.CotangentBundle.nonempty_twistedHomology_codiscPair_iso_twistedHomology`), from
  the Thom isomorphism with local coefficients
  ({name (full := TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology)}`nonempty_twistedHomology_thomPair_iso_twistedHomology`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`). The inclusion of
  $`(D\cdot M, S\cdot M)` into the Thom pair is a homotopy equivalence on both spaces, so it is an
  isomorphism on homology with local coefficients
  ({forward}`TauCeti.CotangentBundle.isIso_twistedHomologyMap_codiscPairMap`).
* with integral coefficients, for a manifold without boundary of positive dimension $`n + 1`,
  $`H_{p+n+1}(D\cdot M, S\cdot M; \mathbb{Z}) \cong H_p(M; o_M)` with coefficients in the
  orientation local system of $`M` itself, the local homology system
  $`x \mapsto H_{n+1}(M, M \setminus \{x\}; \mathbb{Z})`
  ({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology_localHomologySystem)}`nonempty_singularHomology_codiscPair_iso_twistedHomology_localHomologySystem`,
  in the namespace {name}`TauCeti.CotangentBundle`). The Riesz isomorphisms identify $`o(T\cdot M)`
  with the orientation local system $`o(TM)` of the tangent bundle
  ({name}`TauCeti.CotangentBundle.signLocalSystemIso`), and $`o(TM)` is the local homology system
  ({name}`TauCeti.Manifold.OrientationCover.signLocalSystemIsoLocalHomologySystem`).

In the top degree, for a compact connected manifold $`M` without boundary of dimension $`n + 1`,
this gives $`H_{2n+2}(D\cdot M, S\cdot M; \mathbb{Z}) \cong H_{n+1}(M; o_M) \cong \mathbb{Z}`,
generated by the twisted fundamental class of $`M`, whether or not $`M` is orientable
({forward}`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_linearEquiv_int`). The
untwisted integral top homology $`H_{n+1}(M; \mathbb{Z})` is $`\mathbb{Z}` or $`0` according as $`M`
has a homological orientation or not, so
$`H_{2n+2}(D\cdot M, S\cdot M; \mathbb{Z}) \cong H_{n+1}(M; \mathbb{Z})` holds exactly when $`M` has
one
({forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_iff_nonempty_homologicalOrientation)}`nonempty_singularHomology_codiscPair_iso_singularHomology_iff_nonempty_homologicalOrientation`,
in the namespace {name}`TauCeti.CotangentBundle`).

## Main definitions

* {forward}`TauCeti.CotangentBundle.codiscPair`: the pair $`(D\cdot M, S\cdot M)`.
* {forward}`TauCeti.CotangentBundle.codiscPairMap`: its inclusion into the Thom pair of $`T\cdot M`.
* {forward}`TauCeti.CotangentBundle.codiscBundleProjHomotopyEquiv`: the projection
  $`D\cdot M \simeq_h M`, with homotopy inverse the zero section.
* {forward}`TauCeti.CotangentBundle.codiscPairSingularHomologyIso`:
  $`H_m(D\cdot M, S\cdot M; K) \cong H_p(M; K)` from a Thom class of $`T\cdot M`.

## Main results

* {forward}`TauCeti.CotangentBundle.isFiberGauge_norm_snd`: the norm of covectors is a fibre gauge.
* {forward}`TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`: $`S\cdot M` is collared in
  $`D\cdot M`.
* {forward}`TauCeti.CotangentBundle.isIso_singularHomologyMap_codiscPairMap`:
  $`(D\cdot M, S\cdot M)` and the Thom pair of $`T\cdot M` have the same relative homology.
* {forward}`TauCeti.CotangentBundle.isIso_twistedHomologyMap_codiscPairMap`: the same with local
  coefficients.
* {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_of_two_eq_zero)}`nonempty_singularHomology_codiscPair_iso_singularHomology_of_two_eq_zero`,
  {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_of_orientation)}`nonempty_singularHomology_codiscPair_iso_singularHomology_of_orientation`,
  {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology)}`nonempty_singularHomology_codiscPair_iso_twistedHomology`,
  in {name}`TauCeti.CotangentBundle`: the Thom isomorphism of the codisc bundle in characteristic
  two, for oriented manifolds, and with orientation-twisted coefficients over any manifold.
* {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology_localHomologySystem)}`nonempty_singularHomology_codiscPair_iso_twistedHomology_localHomologySystem`,
  in {name}`TauCeti.CotangentBundle`: the integral Thom isomorphism of the codisc bundle with
  coefficients in the homological orientation system of $`M`.
* {forward}`TauCeti.CotangentBundle.nonempty_twistedHomology_codiscPair_iso_twistedHomology`: the
  Thom isomorphism of the codisc bundle with coefficients in a local system on $`M`.
* {forward}`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_linearEquiv_int`: the top
  relative homology of $`(D\cdot M, S\cdot M)` is $`\mathbb{Z}` for a compact connected $`M`,
  orientable or not.
* {forward (full := TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_singularHomology_iff_nonempty_homologicalOrientation)}`nonempty_singularHomology_codiscPair_iso_singularHomology_iff_nonempty_homologicalOrientation`,
  in the namespace {name}`TauCeti.CotangentBundle`: it is isomorphic to the untwisted top homology
  of $`M` exactly when $`M` has a homological orientation.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), Theorem 10.4 and §12.
* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4 (the zero-energy part of symplectic
  homology) and Proposition 5.9.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Module
open scoped Manifold

universe u

namespace TauCeti

namespace CotangentBundle

section Pair

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

variable (I M) in
/-- The pair $`(D\cdot M, S\cdot M)` of the unit codisc bundle and the unit cosphere bundle of a
Riemannian manifold. -/
abbrev codiscPair : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of (CotangentBundle I M))
    (cosphereBundle_subset_codiscBundle (I := I) (M := M))

variable (I M) in
/-- The inclusion of the pair $`(D\cdot M, S\cdot M)` into the Thom pair
$`(T\cdot M, T\cdot M \setminus 0)` of the cotangent bundle. -/
def codiscPairMap :
    codiscPair I M ⟶ thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (TopCat.ofHom (ContinuousMap.inclusion fun _ hz ↦
      mem_zeroSectionCompl.2 (snd_ne_zero_of_mem_cosphereBundle hz)))
    (by ext; rfl)

/-- The inclusion of $`(D\cdot M, S\cdot M)` into the Thom pair is the inclusion of $`D\cdot M` into
$`T\cdot M`. -/
@[simp]
theorem codiscPairMap_fst_apply (z : codiscBundle I M) :
    TopPair.Hom.fst (codiscPairMap I M) z = z.val :=
  (rfl)

/-- The inclusion of $`(D\cdot M, S\cdot M)` into the Thom pair maps $`S\cdot M` into
$`T\cdot M \setminus 0` by inclusion. -/
theorem codiscPairMap_snd_apply (z : cosphereBundle I M) :
    (TopPair.Hom.snd (codiscPairMap I M) z).val = z.val :=
  (rfl)

omit [IsManifold I 1 M] in
variable (I M) in
/-- The unit codisc bundle $`D\cdot M` is the disc bundle of the norm of covectors. -/
theorem codiscBundle_eq_gaugeDiscBundle :
    codiscBundle I M = gaugeDiscBundle fun z : CotangentBundle I M ↦ ‖z.snd‖ := by
  ext; simp

variable (I M) in
/-- The pair $`(D\cdot M, S\cdot M)` is the disc-sphere pair of the norm of covectors. -/
theorem codiscPair_eq_gaugeDiscSpherePair :
    codiscPair I M = gaugeDiscSpherePair fun z : CotangentBundle I M ↦ ‖z.snd‖ :=
  TopPair.ofInclusion_congr _ _ (by ext; simp) (codiscBundle_eq_gaugeDiscBundle I M)

/-- Transport along the identification of $`D\cdot M` with the disc bundle of the norm of covectors
does not move the underlying covector. -/
@[simp]
theorem coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_apply (z : (codiscPair I M).fst) :
    (eqToHom (congrArg (fun P : TopPair.{u} ↦ P.fst) (codiscPair_eq_gaugeDiscSpherePair I M))
      z).val = z.val :=
  ((Subtype.heq_iff_coe_eq fun _ ↦ mem_codiscBundle.trans
    (mem_gaugeDiscBundle (ρ := fun z : CotangentBundle I M ↦ ‖z.snd‖)).symm).1
      (eqToHom_apply_heq (congrArg (fun P : TopPair.{u} ↦ P.fst)
        (codiscPair_eq_gaugeDiscSpherePair I M)) z).symm).symm

/-- Transport along the identification of the disc bundle of the norm of covectors with $`D\cdot M`
does not move the underlying covector. -/
@[simp]
theorem coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_symm_apply
    (z : (gaugeDiscSpherePair fun z : CotangentBundle I M ↦ ‖z.snd‖).fst) :
    (eqToHom (congrArg (fun P : TopPair.{u} ↦ P.fst)
      (codiscPair_eq_gaugeDiscSpherePair I M).symm) z).val = z.val := by
  rw [← coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_apply, ← ConcreteCategory.comp_apply,
    eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- The norm of covectors is a fibre gauge on the cotangent bundle: it is continuous, positively
homogeneous on each cotangent space and positive off the zero section. Its disc and sphere bundles
are $`D\cdot M` and $`S\cdot M`. -/
theorem isFiberGauge_norm_snd : IsFiberGauge fun z : CotangentBundle I M ↦ ‖z.snd‖ :=
  isFiberGauge_norm (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    continuous_norm_snd

/-- *The cosphere bundle is collared in the codisc bundle*, by shrinking along the rays,
$`(z, t) \mapsto (1 - t / 2) \cdot z` ({name}`TauCeti.IsFiberGauge.gaugeSphereCollar`). -/
theorem isCollared_inclusion_cosphereBundle :
    IsCollared (Set.inclusion (cosphereBundle_subset_codiscBundle (I := I) (M := M))) :=
  (isFiberGauge_norm_snd (I := I) (M := M)).isCollared_inclusion_of_eq (by ext; simp)
    (codiscBundle_eq_gaugeDiscBundle I M) _

variable (I M) in
/-- *The unit codisc bundle is homotopy equivalent to the base* through the projection, with
homotopy inverse the zero section ({name}`TauCeti.gaugeDiscBundleProjHomotopyEquiv` for the fibre
gauge $`z \mapsto \lVert z_2 \rVert`). -/
def codiscBundleProjHomotopyEquiv : ContinuousMap.HomotopyEquiv (codiscBundle I M) M :=
  (Homeomorph.setCongr (codiscBundle_eq_gaugeDiscBundle I M)).toHomotopyEquiv.trans
    (gaugeDiscBundleProjHomotopyEquiv (isFiberGauge_norm_snd (I := I) (M := M)))

@[simp]
theorem codiscBundleProjHomotopyEquiv_apply (z : codiscBundle I M) :
    codiscBundleProjHomotopyEquiv I M z = z.val.proj := by
  simp only [codiscBundleProjHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, Homeomorph.setCongr_apply,
    gaugeDiscBundleProjHomotopyEquiv_apply]

/-- The homotopy inverse of $`D\cdot M \simeq_h M` is the zero section. -/
@[simp]
theorem coe_codiscBundleProjHomotopyEquiv_symm_apply (b : M) :
    ((codiscBundleProjHomotopyEquiv I M).symm b : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) b := by
  rw [codiscBundleProjHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm_trans,
    ← Homeomorph.symm_toHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, Homeomorph.setCongr_symm_apply,
    coe_gaugeDiscBundleProjHomotopyEquiv_symm_apply]

/-- The inclusion of $`(D\cdot M, S\cdot M)` into the Thom pair is the inclusion of the disc-sphere
pair of the norm of covectors, once the two pairs are identified. -/
theorem codiscPairMap_eq_eqToHom_comp :
    codiscPairMap I M = eqToHom (codiscPair_eq_gaugeDiscSpherePair I M) ≫
      gaugeDiscSpherePairMap isFiberGauge_norm_snd :=
  TopPair.hom_ext_of_fst _ (by
    ext z
    simp only [TopPair.Hom.fst_comp, MorphismProperty.Comma.eqToHom_right, TopCat.hom_comp,
      ContinuousMap.comp_apply]
    refine (codiscPairMap_fst_apply z).trans (.trans ?_ (gaugeDiscSpherePairMap_fst_apply _ _).symm)
    exact (coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_apply z).symm)

/-- *The codisc bundle pair has the relative homology of the Thom pair.* The inclusion of
$`(D\cdot M, S\cdot M)` into the Thom pair $`(T\cdot M, T\cdot M \setminus 0)` of the cotangent
bundle induces isomorphisms on relative singular homology, with coefficients in any abelian category
with coproducts. -/
theorem isIso_singularHomologyMap_codiscPairMap {C : Type*} [Category C] [HasCoproducts.{u} C]
    [Abelian C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (codiscPairMap I M) R n) := by
  rw [codiscPairMap_eq_eqToHom_comp, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_eqToHom]
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap (isFiberGauge_norm_snd (I := I) (M := M))
    R n
  infer_instance

/-- *The codisc bundle pair has the relative homology of the Thom pair, with local coefficients.*
The inclusion of $`(D\cdot M, S\cdot M)` into the Thom pair $`(T\cdot M, T\cdot M \setminus 0)` of
the cotangent bundle induces isomorphisms on relative homology with coefficients in every local
system {lean}`L` on $`T\cdot M`, restricted to $`D\cdot M`: on both spaces it is the inclusion of
the disc or sphere bundle of the norm of covectors, a homotopy equivalence by radial rescaling
({name}`TauCeti.isIso_twistedHomologyMap_gaugeDiscSpherePairMap`). -/
theorem isIso_twistedHomologyMap_codiscPairMap {R : Type*} [Ring R]
    (L : LocalCoefficientSystem.{_, u, u} R
      (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).fst) (n : ℕ) :
    IsIso (TopPair.twistedHomologyMap (codiscPairMap I M) L n) := by
  rw [codiscPairMap_eq_eqToHom_comp, TopPair.twistedHomologyMap_comp]
  have := isIso_twistedHomologyMap_gaugeDiscSpherePairMap
    (isFiberGauge_norm_snd (I := I) (M := M)) L n
  infer_instance

variable (I M) in
/-- *The Thom isomorphism of the codisc bundle.* For a Thom class {lean}`u` of the cotangent bundle
of a Riemannian manifold of dimension $`n`, with coefficients in a commutative ring {lean}`K`, the
relative homology of $`(D\cdot M, S\cdot M)` is the homology of {lean}`M` shifted by $`n`:
$`H_m(D\cdot M, S\cdot M; K) \cong H_p(M; K)` for $`n + p = m`. It is the inclusion into the Thom
pair of $`T\cdot M` followed by the homology Thom isomorphism $`x \mapsto \pi_*(x \frown u)`. -/
def codiscPairSingularHomologyIso (K : Type u) [CommRing K] (p m : ℕ)
    (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (codiscPair I M).singularHomology (ModuleCat.of K K) m ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj (TopCat.of M) :=
  eqToIso (congrArg (TopPair.singularHomology · (ModuleCat.of K K) m)
      (codiscPair_eq_gaugeDiscSpherePair I M)) ≪≫
    gaugeDiscSpherePairSingularHomologyIso (isFiberGauge_norm_snd (I := I) (M := M)) p m
      (by rw [ContinuousLinearMap.dual_finrank_eq, h]) u hu

/-- The Thom isomorphism of the codisc bundle is induced by the inclusion into the Thom pair of
$`T\cdot M` followed by the homology Thom map $`x \mapsto \pi_*(x \frown u)`. -/
@[simp]
theorem codiscPairSingularHomologyIso_hom (K : Type u) [CommRing K] (p m : ℕ)
    (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (codiscPairSingularHomologyIso I M K p m h u hu).hom =
      TopPair.singularHomologyMap (codiscPairMap I M) (ModuleCat.of K K) m ≫
        homologyThomMap (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (ModuleCat.of K K)
          (finrank ℝ (E →L[ℝ] ℝ)) p m (by rw [ContinuousLinearMap.dual_finrank_eq, h]) u := by
  simp [codiscPairSingularHomologyIso, codiscPairMap_eq_eqToHom_comp,
    TopPair.singularHomologyMap_comp]

/-- *The Thom isomorphism of the codisc bundle in characteristic two.* For a Riemannian manifold
of dimension $`n`, orientable or not, and a commutative ring {lean}`K` in which $`2 = 0`, such as
{lean}`ZMod 2`, $`H_{p+n}(D\cdot M, S\cdot M; K) \cong H_p(M; K)` in every degree {lean}`p`. -/
theorem nonempty_singularHomology_codiscPair_iso_singularHomology_of_two_eq_zero (K : Type u)
    [CommRing K] (h2 : (2 : K) = 0) (p : ℕ) :
    Nonempty ((codiscPair I M).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of M)) :=
  let ⟨u, hu⟩ := exists_isThomClass_of_two_eq_zero
    (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K h2
  ⟨codiscPairSingularHomologyIso I M K p _ rfl u hu⟩

end Pair

/-! ### Oriented manifolds -/

section Orientation

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] {ι : Type*} [Fintype ι]

/-- *The Thom isomorphism of the codisc bundle of an oriented manifold.* For an oriented
Riemannian manifold of dimension $`n` and every commutative ring {lean}`K`, $`\mathbb{Z}` included,
$`H_{p+n}(D\cdot M, S\cdot M; K) \cong H_p(M; K)` in every degree {lean}`p`. -/
theorem nonempty_singularHomology_codiscPair_iso_singularHomology_of_orientation
    (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type u) ι) (K : Type u) [CommRing K]
    (p : ℕ) :
    Nonempty ((codiscPair I M).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of M)) :=
  let ⟨u, hu⟩ := (orientation I hι o).exists_isThomClass
    (by rw [ContinuousLinearMap.dual_finrank_eq, hι]) K
  ⟨codiscPairSingularHomologyIso I M K p _ rfl u hu⟩

end Orientation

/-! ### Orientation-twisted coefficients -/

section Twisted

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  {ι : Type} [Fintype ι]

/-- *The Thom isomorphism of the codisc bundle with orientation-twisted coefficients.* For a
Riemannian manifold of dimension $`n`, compact or not, orientable or not, and every commutative ring
{lean}`K`, $`\mathbb{Z}` included,
$`H_{p+n}(D\cdot M, S\cdot M; K) \cong H_p(M; o(T\cdot M) \otimes K)` in every degree {lean}`p`,
with coefficients in the orientation local system $`o(T\cdot M)` of the cotangent bundle.
-/
theorem nonempty_singularHomology_codiscPair_iso_twistedHomology
    (hι : Fintype.card ι = finrank ℝ (E →L[ℝ] ℝ)) (K : Type u) [CommRing K] (p : ℕ) :
    Nonempty ((codiscPair I M).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      LocalCoefficientSystem.twistedHomology
        (VectorBundleOrientationCover.signLocalSystem (E →L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K hι) p) := by
  have := isIso_singularHomologyMap_codiscPairMap (I := I) (M := M) (ModuleCat.of K K)
    (finrank ℝ E + p)
  obtain ⟨e⟩ := open VectorBundleOrientationCover in
    nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem
      (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) hι K p
  rw [ContinuousLinearMap.dual_finrank_eq, Nat.add_comm] at e
  exact ⟨asIso (TopPair.singularHomologyMap (codiscPairMap I M) (ModuleCat.of K K) _) ≪≫ e⟩

end Twisted

/-! ### Arbitrary local coefficients -/

section LocalSystem

open MonoidalCategory

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  {ι : Type} [Fintype ι]

/-- *The Thom isomorphism of the codisc bundle with coefficients in a local system.* For a
path-connected Riemannian manifold {lean}`M` of dimension $`n`, orientable or not, which is locally
path-connected and semilocally simply connected, a commutative ring {lean}`K` and a local system
{lean}`L` of {lean}`K`-modules on {lean}`M`,
$`H_{p+n}(D\cdot M, S\cdot M; \pi^*L) \cong H_p(M; L \otimes o(T\cdot M))` in every degree
{lean}`p`, where $`\pi^*L` is pulled back along the projection $`D\cdot M \to M` and $`o(T\cdot M)`
is the orientation local system of the cotangent bundle. -/
theorem nonempty_twistedHomology_codiscPair_iso_twistedHomology [LocallyPathConnectedSpace M]
    [PathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
    (hι : Fintype.card ι = finrank ℝ (E →L[ℝ] ℝ)) (K : Type u) [CommRing K]
    (L : LocalCoefficientSystem.{u, u, u} K (TopCat.of M)) (p : ℕ) :
    Nonempty ((codiscPair I M).twistedHomology
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (codiscPairMap I M)).hom).obj
          ((LocalCoefficientSystem.pullback
            (thomPairProj (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).hom).obj L))
        (finrank ℝ E + p) ≅
      LocalCoefficientSystem.twistedHomology
        (L ⊗ VectorBundleOrientationCover.signLocalSystem (E →L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K hι) p) := by
  have := isIso_twistedHomologyMap_codiscPairMap (I := I) (M := M)
    ((LocalCoefficientSystem.pullback
      (thomPairProj (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).hom).obj L)
    (finrank ℝ E + p)
  obtain ⟨e⟩ := VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology
    (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) hι K L p
  rw [ContinuousLinearMap.dual_finrank_eq, Nat.add_comm] at e
  exact ⟨asIso (TopPair.twistedHomologyMap (codiscPairMap I M) _ _) ≪≫ e⟩

end LocalSystem

/-! ### Coefficients in the homological orientation system -/

section Homological

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- *The Thom isomorphism of the codisc bundle with coefficients in the orientation system of
{lean}`M`.* For a Riemannian manifold {lean}`M` without boundary of dimension $`n + 1`, compact or
not, orientable or not, $`H_{p+n+1}(D\cdot M, S\cdot M; \mathbb{Z}) \cong H_p(M; o_M)` in every
degree {lean}`p`, where $`o_M` is the orientation local system of {lean}`M` built from local
homology, $`x \mapsto H_{n+1}(M, M \setminus \{x\}; \mathbb{Z})`
({name}`TauCeti.localHomologySystem`). The orientation local system of the cotangent bundle in
{name}`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology` is
identified with that of the tangent bundle by the Riesz isomorphisms
({name}`TauCeti.CotangentBundle.signLocalSystemIso`), and that one with $`o_M`
({name}`TauCeti.Manifold.OrientationCover.signLocalSystemIsoLocalHomologySystem`). -/
theorem nonempty_singularHomology_codiscPair_iso_twistedHomology_localHomologySystem {n : ℕ}
    (hE : finrank ℝ E = n + 1) (p : ℕ) :
    Nonempty ((codiscPair 𝓘(ℝ, E) M).singularHomology (ModuleCat.of ℤ ℤ) (n + 1 + p) ≅
      LocalCoefficientSystem.twistedHomology (X := TopCat.of M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E (n + 1))
        p) := by
  obtain ⟨e⟩ := nonempty_singularHomology_codiscPair_iso_twistedHomology (I := 𝓘(ℝ, E)) (M := M)
    ((Fintype.card_fin _).trans ContinuousLinearMap.dual_finrank_eq.symm) ℤ p
  -- The degree `finrank ℝ E + p` of the cotangent statement is `n + 1 + p`.
  exact ⟨eqToIso (by rw [hE]) ≪≫ e ≪≫ HomologicalComplex.homologyMapIso
    (LocalCoefficientSystem.twistedChainComplexCoefficientIso
      ((signLocalSystemIso 𝓘(ℝ, E) ℤ (Fintype.card_fin _)).symm ≪≫
        Manifold.OrientationCover.signLocalSystemIsoLocalHomologySystem hE)) p⟩

/-! ### The top degree -/

variable [CompactSpace M] [ConnectedSpace M]

/-- *The top relative homology of the codisc bundle is infinite cyclic.* For a compact connected
Riemannian manifold {lean}`M` without boundary of dimension $`n + 1`, orientable or not,
$`H_{2n+2}(D\cdot M, S\cdot M; \mathbb{Z}) \cong \mathbb{Z}`. The twisted Thom isomorphism
identifies this group with the top homology $`H_{n+1}(M; o(TM))` of {lean}`M` with coefficients in
its orientation local system, which is generated freely by the twisted fundamental class
$`[M]_{\mathrm{or}}` ({name}`TauCeti.Manifold.OrientationCover.twistedFundamentalClassEquiv`). -/
theorem nonempty_singularHomology_codiscPair_linearEquiv_int {n : ℕ} (hE : finrank ℝ E = n + 1) :
    Nonempty (((codiscPair 𝓘(ℝ, E) M).singularHomology (ModuleCat.of ℤ ℤ) (n + 1 + (n + 1)) :
      ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_singularHomology_codiscPair_iso_twistedHomology (I := 𝓘(ℝ, E)) (M := M)
    ((Fintype.card_fin _).trans ContinuousLinearMap.dual_finrank_eq.symm) ℤ (n + 1)
  -- The degree `finrank ℝ E + (n + 1)` of the cotangent statement is `n + 1 + (n + 1)`, the
  -- orientation local system of `T*M` is that of `TM`, and the latter is the sign local system
  -- of the orientation cover, in which `[M]_or` lives (on its projection read as the abbreviation
  -- `projHom`).
  let f := eqToIso (by rw [hE]) ≪≫ e ≪≫ HomologicalComplex.homologyMapIso
    (LocalCoefficientSystem.twistedChainComplexCoefficientIso
      ((signLocalSystemIso 𝓘(ℝ, E) ℤ (Fintype.card_fin _)).symm ≪≫
        eqToIso (VectorBundleOrientationCover.signLocalSystem_def _)))
      (n + 1)
  exact ⟨f.toLinearEquiv.trans (Manifold.OrientationCover.twistedFundamentalClassEquiv M hE).symm⟩

/-- *The untwisted top-degree Thom isomorphism of the codisc bundle detects orientability.* For a
compact connected Riemannian manifold {lean}`M` without boundary of dimension $`n + 1`, the relative
homology $`H_{2n+2}(D\cdot M, S\cdot M; \mathbb{Z})` is isomorphic to $`H_{n+1}(M; \mathbb{Z})`
exactly when {lean}`M` has a homological orientation. The first group is always $`\mathbb{Z}`
({name}`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_linearEquiv_int`), while the
second is $`\mathbb{Z}` when {lean}`M` has a homological orientation and $`0` otherwise, as for the
real projective plane, so that the Thom isomorphism with integral coefficients needs the twist by
the orientation local system there. -/
theorem
    nonempty_singularHomology_codiscPair_iso_singularHomology_iff_nonempty_homologicalOrientation
    {n : ℕ} (hE : finrank ℝ E = n + 1) :
    Nonempty ((codiscPair 𝓘(ℝ, E) M).singularHomology (ModuleCat.of ℤ ℤ) (n + 1 + (n + 1)) ≅
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of M)) ↔
      Nonempty (HomologicalOrientation M E (n + 1)) := by
  obtain ⟨e⟩ := nonempty_singularHomology_codiscPair_linearEquiv_int (M := M) hE
  let U := uliftIntHomologyIso (TopCat.of M) (n + 1)
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨o⟩ ↦ ?_⟩
  · -- `Hₙ₊₁(M; ℤ)` is isomorphic to `ℤ`, hence nontrivial, so `M` has a homological orientation.
    have : Nontrivial ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ))
        (n + 1) : ModuleCat.{0} ℤ) :=
      (e.symm.trans (f ≪≫ U.symm).toLinearEquiv).symm.toEquiv.nontrivial
    exact (nontrivial_singularHomology_iff_nonempty_homologicalOrientation hE).1 this
  · -- Both groups are `ℤ`, the second through the fundamental class of `o`.
    exact ⟨(e.trans ((o.fundamentalClassEquiv hE).trans U.toLinearEquiv)).toModuleIso⟩

end Homological

end CotangentBundle

end TauCeti
