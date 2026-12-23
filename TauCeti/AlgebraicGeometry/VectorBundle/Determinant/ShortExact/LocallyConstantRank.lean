/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of an extension of vector bundles of locally constant rank

Let $`0 \to E \to F \to G \to 0` be a short exact sequence of finite locally free sheaves on a
scheme $`X`. Their ranks are only locally constant, with
$`\operatorname{rank} F = \operatorname{rank} E + \operatorname{rank} G`, and the determinant
$`\det E` is the invertible sheaf $`\bigwedge^{\operatorname{rank} E} E`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det)}`FiniteLocallyFreeSheaf.det`).
This file constructs the isomorphism

$`\det E \otimes \det G \cong \det F`

of invertible sheaves
({forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.detShortExactIso)}`FiniteLocallyFreeSheaf.detShortExactIso`),
and deduces that the class of $`\det F` in the Picard group is the product of the classes of
$`\det E` and $`\det G`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact)}`LineBundleClass.mk_det_of_shortExact`).

Over an open $`U` on which $`E` and $`G` have constant ranks $`a` and $`b`, the restricted sequence
is a short exact sequence of vector bundles of constant ranks, and the isomorphism there
({forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictDetShortExactIso)}`FiniteLocallyFreeSheaf.restrictDetShortExactIso`)
is, through the identifications of the restricted determinants with top exterior powers, the
constant-rank determinant of the extension
{name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinantShortExactIso)}`FiniteLocallyFreeSheaf.determinantShortExactIso`,
which wedges sections of $`E` with lifts of sections of $`G`, the subsheaf first. The loci
$`\{\operatorname{rank} E = a\} \cap \{\operatorname{rank} G = b\}` form a cover of $`X` by pairwise
disjoint opens, along which these isomorphisms glue
({name (full := TauCeti.AlgebraicGeometry.Scheme.Modules.isoOfClopenCover)}`Scheme.Modules.isoOfClopenCover`);
the glued isomorphism restricts to them
({forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_detShortExactIso_hom)}`FiniteLocallyFreeSheaf.pullback_map_detShortExactIso_hom`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictDetShortExactIso`: over an open
  where $`E` and $`G` have constant ranks, the determinant of the restricted extension;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.detShortExactIso`: the isomorphism
  $`\det E \otimes \det G \cong \det F` of invertible sheaves;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact`: the class of $`\det F`
  in the Picard group is the product of the classes of $`\det E` and $`\det G`.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open scoped Function

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- *The determinant of an extension over an open of constant ranks.* Over an open {lean}`U` on
which {lean}`E` and {lean}`G` have constant ranks {lean}`a` and {lean}`b`, the isomorphism
$`\det E \otimes \det G \cong \det F` of the restrictions to {lean}`U`: the constant-rank
determinant {name}`determinantShortExactIso` of the restricted extension
$`0 \to E|_U \to F|_U \to G|_U \to 0`, read through the comparisons {name}`pullbackDetIso` and
{name}`detIsoDeterminant` of the restricted determinants with the top exterior powers
$`\bigwedge^a (E|_U)`, $`\bigwedge^b (G|_U)` and $`\bigwedge^{a+b} (F|_U)`. The constant-rank
isomorphism wedges sections of $`E|_U` with lifts of sections of $`G|_U`, the subsheaf first. -/
def restrictDetShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens)
    {a b : ℕ} (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (InvertibleSheaf.pullback U.ι).obj (InvertibleSheaf.tensorProduct (det E) (det G)) ≅
      (InvertibleSheaf.pullback U.ι).obj (det F) :=
  InvertibleSheaf.pullbackTensorProductIso U.ι (det E) (det G) ≪≫
    InvertibleSheaf.tensorProductCongrLeft
      (pullbackDetIsoDeterminant U.ι E fun x ↦ ha _ x.property) ≪≫
    InvertibleSheaf.tensorProductCongrRight
      (pullbackDetIsoDeterminant U.ι G fun x ↦ hb _ x.property) ≪≫
    determinantShortExactIso (E := pullbackFixedRank U.ι E fun x ↦ ha _ x.property)
      (G := pullbackFixedRank U.ι G fun x ↦ hb _ x.property)
      (F := pullbackFixedRank U.ι F fun x ↦ (rank_apply_of_shortExact h _).trans
        (congrArg₂ (· + ·) (ha _ x.property) (hb _ x.property)))
      (h.map_of_exact (Scheme.Modules.pullback U.ι)) ≪≫
    (pullbackDetIsoDeterminant U.ι F _).symm

/-- The forward map of {name}`restrictDetShortExactIso`: the restricted tensor product is compared
with $`\bigwedge^a (E|_U) \otimes \bigwedge^b (G|_U)` through
{name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso)}`pullbackTensorProductIso`
and {name}`pullbackDetIsoDeterminant`, then mapped by the constant-rank determinant
{name}`determinantShortExactIso` of the restricted extension to $`\bigwedge^{a+b} (F|_U)`, which
{name}`pullbackDetIsoDeterminant` identifies with the restriction of {lean}`det F`. -/
theorem restrictDetShortExactIso_hom (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens)
    {a b : ℕ} (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (restrictDetShortExactIso h U ha hb).hom =
      (InvertibleSheaf.pullbackTensorProductIso U.ι (det E) (det G)).hom ≫
        (InvertibleSheaf.tensorProductCongrLeft
          (pullbackDetIsoDeterminant U.ι E fun x ↦ ha _ x.property)).hom ≫
        (InvertibleSheaf.tensorProductCongrRight
          (pullbackDetIsoDeterminant U.ι G fun x ↦ hb _ x.property)).hom ≫
        (determinantShortExactIso (E := pullbackFixedRank U.ι E fun x ↦ ha _ x.property)
          (G := pullbackFixedRank U.ι G fun x ↦ hb _ x.property)
          (F := pullbackFixedRank U.ι F fun x ↦ (rank_apply_of_shortExact h _).trans
            (congrArg₂ (· + ·) (ha _ x.property) (hb _ x.property)))
          (h.map_of_exact (Scheme.Modules.pullback U.ι))).hom ≫
        (pullbackDetIsoDeterminant U.ι F _).inv :=
  (rfl)

/- Membership in the open set `(E.rankLocus n).toOpens` is membership in the clopen set
`E.rankLocus n` by definition (`Clopens.toOpens` keeps the carrier), so `mem_rankLocus` applies
to it directly, as `LocallyConstant.mem_fiberClopens` does in
`LocallyConstant.iSup_toOpens_fiberClopens`. -/

/-- The open set where {lean}`E` has rank $`a` and {lean}`G` has rank $`b`. -/
private abbrev rankPairLocus (E G : FiniteLocallyFreeSheaf X) (p : ULift.{u} (ℕ × ℕ)) :
    X.Opens :=
  (E.rankLocus p.down.1).toOpens ⊓ (G.rankLocus p.down.2).toOpens

private lemma iSup_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    ⨆ p, rankPairLocus E G p = ⊤ :=
  (Equiv.ulift.surjective.iSup_comp _).trans (iSup_toOpens_rankLocus_inf_toOpens_rankLocus E G)

private lemma pairwise_disjoint_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    Pairwise (Disjoint on rankPairLocus E G) := by
  intro p q hpq
  refine disjoint_iff_inf_le.2 fun x ⟨hp, hq⟩ ↦ hpq (ULift.ext (Prod.ext ?_ ?_))
  · exact (mem_rankLocus.1 hp.1).symm.trans (mem_rankLocus.1 hq.1)
  · exact (mem_rankLocus.1 hp.2).symm.trans (mem_rankLocus.1 hq.2)

/-- The determinant of the extension, pulled back to the locus where {lean}`E` and {lean}`G` have
ranks $`p = (a, b)`, as an isomorphism of pulled-back $`\mathcal{O}_X`-modules. -/
private def pullbackRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj (det F).obj :=
  (SheafOfModules.isInvertible _).ι.mapIso
    (restrictDetShortExactIso h (rankPairLocus E G p)
      (fun _ hx ↦ mem_rankLocus.1 hx.1) fun _ hx ↦ mem_rankLocus.1 hx.2)

/-- The forward map of {name}`pullbackRankPairLocusIso` is {name}`restrictDetShortExactIso` on
underlying modules. -/
private lemma pullbackRankPairLocusIso_hom (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (pullbackRankPairLocusIso h p).hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm ≫
        (restrictDetShortExactIso h (rankPairLocus E G p)
          (fun _ hx ↦ mem_rankLocus.1 hx.1)
          fun _ hx ↦ mem_rankLocus.1 hx.2).hom.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj _ _) :=
  -- Both `eqToHom`s are identities: the underlying module of a pulled-back line bundle is the
  -- pulled-back module.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The determinant of the extension, restricted to the locus where {lean}`E` and {lean}`G` have
ranks $`p = (a, b)`, as an isomorphism of restricted $`\mathcal{O}_X`-modules. -/
private def restrictRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (restrictFunctor (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (restrictFunctor (rankPairLocus E G p).ι).obj (det F).obj :=
  (restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _ ≪≫ pullbackRankPairLocusIso h p ≪≫
    ((restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _).symm

/-- *The determinant of an extension of vector bundles.* For a short exact sequence
$`0 \to E \to F \to G \to 0` of finite locally free sheaves, of locally constant ranks, the
isomorphism $`\det E \otimes \det G \cong \det F` of invertible sheaves. On the locus where
{lean}`E` and {lean}`G` have ranks $`a` and $`b` it is {name}`restrictDetShortExactIso`
({forward}`pullback_map_detShortExactIso_hom`), the constant-rank determinant of the restricted
extension, which wedges sections of {lean}`E` with lifts of sections of {lean}`G`, the subsheaf
first. -/
def detShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) :
    InvertibleSheaf.tensorProduct (det E) (det G) ≅ det F :=
  ObjectProperty.isoMk _ <| Scheme.Modules.isoOfClopenCover (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)

/-- *Characterization of {name}`detShortExactIso`.* Over the locus
$`\{\operatorname{rank} E = a\} \cap \{\operatorname{rank} G = b\}`, the determinant of the
extension is the constant-rank determinant {name}`restrictDetShortExactIso` of the restricted
extension. Since these loci cover {lean}`X` ({name}`iSup_toOpens_rankLocus_inf_toOpens_rankLocus`),
this determines {name}`detShortExactIso`. -/
theorem pullback_map_detShortExactIso_hom (h : (ShortComplex.mk f g hz).ShortExact) (a b : ℕ) :
    (InvertibleSheaf.pullback
        (Scheme.Opens.ι ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens))).map
        (detShortExactIso h).hom =
      (restrictDetShortExactIso h ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens)
        (fun _ hx ↦ mem_rankLocus.1 hx.1) fun _ hx ↦ mem_rankLocus.1 hx.2).hom := by
  ext1
  have hglue := Scheme.Modules.restrictFunctor_map_isoOfClopenCover_hom (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)
    ⟨(a, b)⟩
  -- Pullback along the inclusion is restriction, under which the glued isomorphism is the
  -- prescribed local one.
  rw [InvertibleSheaf.pullback_map, ← NatIso.naturality_1 (restrictFunctorIsoPullback _),
    detShortExactIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, hglue]
  simp [restrictRankPairLocusIso, pullbackRankPairLocusIso_hom]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- *The determinant is multiplicative on extensions.* For a short exact sequence
$`0 \to E \to F \to G \to 0` of finite locally free sheaves, of locally constant ranks, the class of
{lean}`det F` in the Picard group is the product of the classes of {lean}`det E` and {lean}`det G`.
-/
theorem mk_det_of_shortExact (h : (ShortComplex.mk f g hz).ShortExact) :
    mk (det F) = mk (det E) * mk (det G) := by
  rw [← mk_tensorProduct, mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (detShortExactIso h).symm⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
