/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Embedded pseudoholomorphic curves, their classes and their configurations

Taubes's count of pseudoholomorphic curves in a symplectic four-manifold $`X` with a compatible
almost complex structure $`J` runs over _configurations_: finite unordered families
$`\{(C_a, m_a)\}` of distinct, mutually disjoint, connected, closed, embedded $`J`-holomorphic
images $`C_a` with positive integer multiplicities $`m_a`, whose total class $`\sum m_a [C_a]` is a
given integral class $`A \in H_2(X; \mathbb{Z})`. A configuration records images, not
parametrizations, so the class $`[C_a]` of an image has to be read off any of its parametrizations.
This file constructs these objects for an almost complex manifold $`(X, J)` modelled on a real
normed space.

* An *embedded pseudoholomorphic curve* ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve` of $`J`)
  is a compact connected Riemann surface $`\Sigma` with an injective $`C^1` immersion
  $`u : \Sigma \to X` which is $`J`-holomorphic. Since $`\Sigma` is compact, $`u` is a $`C^1`
  embedding as soon as $`X` is Hausdorff
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.isSmoothEmbedding`). Its class is
  $`u_*[\Sigma] \in H_2(X; \mathbb{Z})`
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`), the image of the fundamental
  class of $`\Sigma` for its complex orientation ({name}`TauCeti.complexFundamentalClass`). Read
  with integer coefficients it is the image $`u_*[\Sigma]_{\mathbb{Z}}` of the integral fundamental
  class ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.uliftIntHomologyIso_homologyClass`).
* *Two parametrizations of one image differ by a biholomorphism.* If $`u : \Sigma \to X` and
  $`u' : \Sigma' \to X` are embedded pseudoholomorphic curves with the same image, then
  $`e = u'^{-1} \circ u` is a homeomorphism; it is $`C^1` because $`u'` is an immersion
  ({name}`ContMDiff.iff_comp_isImmersion`), and its derivative is complex linear because
  $`du' \circ de = du` intertwines the complex structures of $`\Sigma` and $`\Sigma'` with $`J` and
  $`du'` is injective ({name}`TauCeti.IsPseudoholomorphicAt.of_comp`). So $`e` is a biholomorphism
  $`\Sigma \simeq \Sigma'` with $`u' \circ e = u`
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.reparam`). Biholomorphisms preserve the complex
  orientation, hence the fundamental class, so *the class depends only on the image*:
  $`u_*[\Sigma] = u'_*[\Sigma']`
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_eq_of_range_eq`). Here the
  $`J`-holomorphicity of both maps matters: it makes the reparametrization holomorphic, hence
  orientation preserving, and not merely a diffeomorphism.
* An *embedded pseudoholomorphic image* ({forward}`TauCeti.IsEmbeddedPseudoholomorphicImage` for
  $`J` and $`S`) is a subset $`S \subseteq X` which is the image of an embedded pseudoholomorphic
  curve. It is nonempty, infinite ({forward}`TauCeti.IsEmbeddedPseudoholomorphicImage.infinite`),
  compact and connected, and closed when $`X` is Hausdorff. Its class
  {forward}`TauCeti.embeddedCurveClass` for $`J` and $`S` is the class of any of its
  parametrizations ({forward}`TauCeti.embeddedCurveClass_range`).
* *Classes are carried by images.* Since $`u` factors through its image, $`u_*[\Sigma]` is the image
  of a class of $`H_2(u(\Sigma); \mathbb{Z})`
  ({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`), so the class of every
  subset $`S` is the image of a class of $`H_2(S; \mathbb{Z})`
  ({forward}`TauCeti.embeddedCurveClass_mem_range`).
* The *configurations* in class $`A` ({forward}`TauCeti.embeddedCurveConfigurations` for $`J` and
  $`A`) are the multiplicity functions $`l : \operatorname{Set}(X) \to_0 \mathbb{N}` whose support
  consists of pairwise disjoint embedded pseudoholomorphic images with $`\sum_S l(S) \cdot [S] = A`
  ({forward}`TauCeti.mem_embeddedCurveConfigurations`). This is the set
  {name}`TauCeti.compatibleConfigurations` of the abstract weighted count
  ({name}`TauCeti.configurationCount`), with the images as candidates, their classes and
  disjointness as compatibility. An image $`S` taken with multiplicity $`m` is a configuration in
  class $`m \cdot [S]` ({forward}`TauCeti.single_mem_embeddedCurveConfigurations_iff`); it is a
  different configuration from a single embedded image whose class is the divisible class
  $`m \cdot [S]`.

Every compact connected Riemann surface is an embedded pseudoholomorphic curve in itself, through
the identity, with class its fundamental class
({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_id`).

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893, §1.
* D. McDuff, _Lectures on Gromov invariants for symplectic 4-manifolds_, arXiv:dg-ga/9606005.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), §2.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

variable (J : SmoothAlmostComplexStructure I X)

/-- An *embedded closed pseudoholomorphic curve* in an almost complex manifold $`(X, J)`: a
compact connected Riemann surface $`\Sigma` with an injective immersion $`u : \Sigma \to X` which is
{lean}`J`-holomorphic for the complex structure of $`\Sigma`. -/
structure EmbeddedPseudoholomorphicCurve where
  /-- The parametrizing Riemann surface. -/
  carrier : Type
  /-- The topology of the Riemann surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The Riemann surface is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The holomorphic charts of the Riemann surface. -/
  [chartedSpace : ChartedSpace ℂ carrier]
  /-- The charts form a complex manifold. -/
  [isManifold : IsManifold 𝓘(ℂ) ∞ carrier]
  /-- The Riemann surface is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The Riemann surface is connected. -/
  [connectedSpace : ConnectedSpace carrier]
  /-- The parametrization. -/
  toFun : carrier → X
  /-- The parametrization is a $`C^1` immersion of the underlying real surface. -/
  isImmersion : Manifold.IsImmersion 𝓘(ℝ, ℂ) I 1 toFun
  /-- The parametrization is injective. -/
  injective : Function.Injective toFun
  /-- The parametrization is {lean}`J`-holomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic (ofComplexManifold ℂ carrier) J toFun

namespace EmbeddedPseudoholomorphicCurve

attribute [instance] topologicalSpace t2Space chartedSpace isManifold compactSpace connectedSpace

variable {J} (C C' : EmbeddedPseudoholomorphicCurve J)

/-- The parametrization of an embedded pseudoholomorphic curve is continuous. -/
theorem continuous : Continuous C.toFun :=
  C.isImmersion.contMDiff.continuous

/-- The differential of an embedded pseudoholomorphic curve vanishes nowhere. -/
theorem mfderiv_ne_zero (x : C.carrier) : mfderiv 𝓘(ℝ, ℂ) I C.toFun x ≠ 0 :=
  mfderiv_ne_zero_of_injective (C.isImmersion.mfderiv_injective one_ne_zero x)

/-- The parametrization as a continuous map. -/
def toContinuousMap : C(C.carrier, X) :=
  ⟨C.toFun, C.continuous⟩

@[simp]
theorem coe_toContinuousMap : ⇑C.toContinuousMap = C.toFun :=
  (rfl)

/-- The *homology class* $`u_*[\Sigma] \in H_2(X; \mathbb{Z})` of an embedded pseudoholomorphic
curve: the image of the fundamental class of the parametrizing Riemann surface, for its complex
orientation. -/
def homologyClass : secondHomology X :=
  (complexHomologicalOrientation C.carrier).mapFundamentalClass Complex.finrank_real_complex
    C.toContinuousMap

theorem homologyClass_def :
    C.homologyClass = (complexHomologicalOrientation C.carrier).mapFundamentalClass
      Complex.finrank_real_complex C.toContinuousMap :=
  (rfl)

/-- The class of an embedded pseudoholomorphic curve, read with integer coefficients, is the image
$`u_*[\Sigma]_{\mathbb{Z}}` of the integral fundamental class of its parametrizing surface. -/
theorem uliftIntHomologyIso_homologyClass :
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass =
      ContinuousMap.singularHomologyMap ℤ 2 C.toContinuousMap
        ((complexHomologicalOrientation C.carrier).intFundamentalClass
          Complex.finrank_real_complex) := by
  rw [uliftIntHomologyIso_hom, homologyClass_def]
  -- The map of the singular homology functor on `TopCat.ofHom u` is
  -- `ContinuousMap.singularHomologyMap` by definition.
  exact (complexHomologicalOrientation C.carrier).map_uliftIntIso_mapFundamentalClass _
    C.toContinuousMap

/-- *The class of an embedded pseudoholomorphic curve is carried by its image*: $`u_*[\Sigma]` is
the image of a class of $`H_2(u(\Sigma); \mathbb{Z})` under the inclusion, since $`u` factors
through its image. -/
theorem homologyClass_mem_range :
    C.homologyClass ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (range C.toFun) ⟶ TopCat.of X)).hom := by
  let g : C(C.carrier, range C.toFun) := ⟨rangeFactorization C.toFun,
    C.continuous.subtype_mk _⟩
  have hg : (⟨Subtype.val, continuous_subtypeVal⟩ : C(range C.toFun, X)).comp g =
      C.toContinuousMap :=
    ContinuousMap.ext fun x ↦ (congrFun C.coe_toContinuousMap x).symm
  refine ⟨(complexHomologicalOrientation C.carrier).mapFundamentalClass
    Complex.finrank_real_complex g, ?_⟩
  rw [← HomologicalOrientation.mapFundamentalClass_comp, hg, homologyClass_def]

/-- A map {lean}`e` between the parametrizing surfaces of two embedded pseudoholomorphic curves with
$`u' \circ e = u` is holomorphic, as soon as it is continuous: the immersion $`u'` makes {lean}`e` a
$`C^1` map, and the Cauchy–Riemann equations of $`u` and $`u'` together with the injectivity of
$`du'` make its derivative complex linear. -/
theorem mdifferentiable_of_toFun_comp_eq {e : C.carrier → C'.carrier} (he : Continuous e)
    (hcomp : C'.toFun ∘ e = C.toFun) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := fun x ↦ by
  refine isPseudoholomorphicAt_ofComplexManifold_iff.1 ?_
  refine IsPseudoholomorphicAt.of_comp (v := C'.toFun) ?_
    (isPseudoholomorphic_iff.1 C'.isPseudoholomorphic (e x))
    (C'.isImmersion.mfderiv_injective one_ne_zero (e x))
    (((ContMDiff.iff_comp_isImmersion C'.isImmersion).2
      ⟨he, hcomp.symm ▸ C.isImmersion.contMDiff⟩).mdifferentiable one_ne_zero x)
  rw [hcomp]
  exact isPseudoholomorphic_iff.1 C.isPseudoholomorphic x

variable [T2Space X]

/-- The parametrization of an embedded pseudoholomorphic curve is a $`C^1` embedding: an injective
continuous map from a compact space to a Hausdorff one is a topological embedding. -/
theorem isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I 1 C.toFun :=
  ⟨C.isImmersion, (C.continuous.isClosedEmbedding C.injective).isEmbedding⟩

/-- The reparametrization between two embedded pseudoholomorphic curves with the same image, as a
homeomorphism of the parametrizing surfaces. -/
private def reparamHomeomorph (h : range C.toFun = range C'.toFun) : C.carrier ≃ₜ C'.carrier :=
  ((C.continuous.isClosedEmbedding C.injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).trans
    (C'.continuous.isClosedEmbedding C'.injective).isEmbedding.toHomeomorph.symm

private theorem toFun_reparamHomeomorph (h : range C.toFun = range C'.toFun) (x : C.carrier) :
    C'.toFun (reparamHomeomorph C C' h x) = C.toFun x :=
  congrArg Subtype.val
    ((C'.continuous.isClosedEmbedding C'.injective).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨C.toFun x, h ▸ mem_range_self x⟩)

/-- *Parametrizations of an embedded image differ by a biholomorphism.* Two embedded
pseudoholomorphic curves $`u : \Sigma \to X` and $`u' : \Sigma' \to X` with the same image are
related by the biholomorphism $`u'^{-1} \circ u : \Sigma \simeq \Sigma'`
({forward}`TauCeti.EmbeddedPseudoholomorphicCurve.toFun_reparam`). -/
def reparam (h : range C.toFun = range C'.toFun) :
    C.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ C'.carrier where
  toEquiv := (reparamHomeomorph C C' h).toEquiv
  contMDiff_toFun := (mdifferentiable_of_toFun_comp_eq C C' (reparamHomeomorph C C' h).continuous
    (funext (toFun_reparamHomeomorph C C' h))).contMDiff
  contMDiff_invFun := by
    refine (mdifferentiable_of_toFun_comp_eq C' C (reparamHomeomorph C C' h).symm.continuous ?_
      ).contMDiff
    funext y
    rw [Function.comp_apply, ← toFun_reparamHomeomorph C C' h, Homeomorph.apply_symm_apply]

/-- The reparametrization $`e : \Sigma \simeq \Sigma'` between two parametrizations of one image
satisfies $`u' \circ e = u`. -/
@[simp]
theorem toFun_reparam (h : range C.toFun = range C'.toFun) (x : C.carrier) :
    C'.toFun (reparam C C' h x) = C.toFun x :=
  toFun_reparamHomeomorph C C' h x

/-- The inverse of the reparametrization $`e : \Sigma \simeq \Sigma'` satisfies
$`u \circ e^{-1} = u'`. -/
@[simp]
theorem toFun_reparam_symm (h : range C.toFun = range C'.toFun) (y : C'.carrier) :
    C.toFun ((reparam C C' h).symm y) = C'.toFun y := by
  rw [← toFun_reparam C C' h, Diffeomorph.apply_symm_apply]

/-- *The class of an embedded curve depends only on its image.* Two embedded pseudoholomorphic
curves with the same image have the same homology class. -/
theorem homologyClass_eq_of_range_eq (h : range C.toFun = range C'.toFun) :
    C.homologyClass = C'.homologyClass := by
  have hcomp :
      C'.toContinuousMap.comp (reparam C C' h).toHomeomorph.toContinuousMap =
        C.toContinuousMap := by
    ext x
    exact toFun_reparam C C' h x
  rw [homologyClass_def, homologyClass_def, ← hcomp]
  exact (reparam C C' h).mapFundamentalClass_complexHomologicalOrientation_comp
    C'.toContinuousMap

/-- *A compact connected Riemann surface in itself.* The identity of a compact connected Riemann
surface $`\Sigma` is an embedded pseudoholomorphic curve for the almost complex structure of
$`\Sigma`. -/
protected def id (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S] :
    EmbeddedPseudoholomorphicCurve (ofComplexManifold ℂ S) where
  carrier := S
  toFun := _root_.id
  isImmersion := Manifold.IsImmersion.id
  injective := Function.injective_id
  isPseudoholomorphic := isPseudoholomorphic_ofComplexManifold_iff.2 mdifferentiable_id

/-- The class of a compact connected Riemann surface in itself is its fundamental class. -/
@[simp]
theorem homologyClass_id (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S] :
    (EmbeddedPseudoholomorphicCurve.id S).homologyClass = complexFundamentalClass S := by
  rw [complexFundamentalClass_def,
    ← (complexHomologicalOrientation S).mapFundamentalClass_id Complex.finrank_real_complex]
  -- The parametrizing surface of `EmbeddedPseudoholomorphicCurve.id S` is `S`, and its
  -- parametrization is the identity.
  rfl

end EmbeddedPseudoholomorphicCurve

/-! ### Embedded pseudoholomorphic images -/

/-- A subset {lean}`S` of {lean}`X` is an *embedded pseudoholomorphic image* when it is the image of
an embedded pseudoholomorphic curve: a connected closed embedded {lean}`J`-holomorphic curve, with
its parametrization forgotten. -/
def IsEmbeddedPseudoholomorphicImage (S : Set X) : Prop :=
  ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S

/-- The *class* $`[S] \in H_2(X; \mathbb{Z})` of an embedded pseudoholomorphic image {lean}`S`: the
class $`u_*[\Sigma]` of any embedded pseudoholomorphic curve $`u : \Sigma \to X` with image
{lean}`S` when {lean}`X` is Hausdorff ({forward}`TauCeti.embeddedCurveClass_range`). It is $`0` for
a subset which is not such an image. -/
def embeddedCurveClass (S : Set X) : secondHomology X :=
  open Classical in
  if h : IsEmbeddedPseudoholomorphicImage J S then h.choose.homologyClass else 0

/-- The *configurations of embedded pseudoholomorphic curves* in class $`A \in H_2(X; \mathbb{Z})`:
the finite unordered families $`\{(C_a, m_a)\}` of distinct, mutually disjoint embedded
pseudoholomorphic images $`C_a` with positive multiplicities $`m_a` and $`\sum m_a [C_a] = A`. A
configuration is recorded as its multiplicity function {lean}`Set X →₀ ℕ`, which forgets the
parametrizations of the images. -/
def embeddedCurveConfigurations (A : secondHomology X) : Set (Set X →₀ ℕ) :=
  compatibleConfigurations Disjoint (embeddedCurveClass J)
    {S | IsEmbeddedPseudoholomorphicImage J S} A

variable {J}

/-- A subset is an embedded pseudoholomorphic image exactly when it is the image of an embedded
pseudoholomorphic curve. -/
theorem isEmbeddedPseudoholomorphicImage_iff {S : Set X} :
    IsEmbeddedPseudoholomorphicImage J S ↔
      ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S :=
  Iff.rfl

/-- The configurations of embedded pseudoholomorphic curves are the compatible configurations of
pairwise disjoint embedded pseudoholomorphic images. -/
theorem embeddedCurveConfigurations_def (A : secondHomology X) :
    embeddedCurveConfigurations J A =
      compatibleConfigurations Disjoint (embeddedCurveClass J)
        {S | IsEmbeddedPseudoholomorphicImage J S} A :=
  (rfl)

/-- The image of an embedded pseudoholomorphic curve is an embedded pseudoholomorphic image. -/
theorem EmbeddedPseudoholomorphicCurve.isEmbeddedPseudoholomorphicImage
    (C : EmbeddedPseudoholomorphicCurve J) : IsEmbeddedPseudoholomorphicImage J (range C.toFun) :=
  ⟨C, rfl⟩

namespace IsEmbeddedPseudoholomorphicImage

variable {S : Set X}

/-- An embedded pseudoholomorphic image is compact. -/
theorem isCompact (hS : IsEmbeddedPseudoholomorphicImage J S) : IsCompact S := by
  obtain ⟨C, rfl⟩ := hS
  exact isCompact_range C.continuous

/-- An embedded pseudoholomorphic image is connected, in particular nonempty. -/
theorem isConnected (hS : IsEmbeddedPseudoholomorphicImage J S) : IsConnected S := by
  obtain ⟨C, rfl⟩ := hS
  exact isConnected_range C.continuous

/-- An embedded pseudoholomorphic image is nonempty. -/
theorem nonempty (hS : IsEmbeddedPseudoholomorphicImage J S) : S.Nonempty :=
  hS.isConnected.nonempty

/-- An embedded pseudoholomorphic image is infinite: it is the injective image of a nonempty
Riemann surface, which has infinitely many points. -/
theorem infinite (hS : IsEmbeddedPseudoholomorphicImage J S) : S.Infinite := by
  obtain ⟨C, rfl⟩ := hS
  have := infinite_of_nontrivial_model (E := ℂ) (X := C.carrier)
  exact Set.infinite_range_of_injective C.injective

/-- An embedded pseudoholomorphic image in a Hausdorff manifold is closed. -/
theorem isClosed [T2Space X] (hS : IsEmbeddedPseudoholomorphicImage J S) : IsClosed S :=
  hS.isCompact.isClosed

end IsEmbeddedPseudoholomorphicImage

theorem embeddedCurveClass_of_not {S : Set X} (hS : ¬IsEmbeddedPseudoholomorphicImage J S) :
    embeddedCurveClass J S = 0 :=
  dite_eq_right hS

variable {A : secondHomology X} {l : Set X →₀ ℕ}

/-- A configuration in class {lean}`A` is a finitely supported multiplicity function on pairwise
disjoint embedded pseudoholomorphic images, the sum of whose classes with these multiplicities
is {lean}`A`. -/
@[simp]
theorem mem_embeddedCurveConfigurations :
    l ∈ embeddedCurveConfigurations J A ↔
      (∀ S ∈ l.support, IsEmbeddedPseudoholomorphicImage J S) ∧
        (l.support : Set (Set X)).Pairwise Disjoint ∧
          ∑ S ∈ l.support, l S • embeddedCurveClass J S = A := by
  simp only [embeddedCurveConfigurations, mem_compatibleConfigurations, Set.subset_def,
    Finset.mem_coe, Set.mem_ofPred_eq, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The empty configuration is a configuration exactly in class $`0`. -/
theorem zero_mem_embeddedCurveConfigurations_iff : 0 ∈ embeddedCurveConfigurations J A ↔ A = 0 :=
  zero_mem_compatibleConfigurations_iff

/-- A single image {lean}`S` taken with multiplicity $`m \ne 0` is a configuration exactly in the
class $`m \cdot [S]`. -/
theorem single_mem_embeddedCurveConfigurations_iff {S : Set X} {m : ℕ} (hm : m ≠ 0) :
    Finsupp.single S m ∈ embeddedCurveConfigurations J A ↔
      IsEmbeddedPseudoholomorphicImage J S ∧ m • embeddedCurveClass J S = A := by
  simp [mem_embeddedCurveConfigurations, Finsupp.support_single _ hm]

/-- *The class of a subset is carried by it*: {lean}`TauCeti.embeddedCurveClass J S` is the image of
a class of $`H_2(S; \mathbb{Z})` under the inclusion. For an embedded pseudoholomorphic image this
is {name}`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`; otherwise the class is
$`0`.
-/
theorem embeddedCurveClass_mem_range (S : Set X) :
    embeddedCurveClass J S ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of S ⟶ TopCat.of X)).hom := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · have hCS := hS.choose_spec
    rw [embeddedCurveClass, dite_eq_left hS]
    generalize hS.choose = C at hCS ⊢
    subst hCS
    exact C.homologyClass_mem_range
  · rw [embeddedCurveClass_of_not hS]
    exact ⟨0, map_zero _⟩

variable [T2Space X]

/-- The class of the image of an embedded pseudoholomorphic curve is the class of the curve. -/
@[simp]
theorem embeddedCurveClass_range (C : EmbeddedPseudoholomorphicCurve J) :
    embeddedCurveClass J (range C.toFun) = C.homologyClass := by
  rw [embeddedCurveClass, dite_eq_left C.isEmbeddedPseudoholomorphicImage]
  exact C.isEmbeddedPseudoholomorphicImage.choose.homologyClass_eq_of_range_eq C
    C.isEmbeddedPseudoholomorphicImage.choose_spec

end TauCeti
