/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Kernels
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Coboundary
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Sigma
public import TauCeti.Geometry.Manifold.Instances.Sigma
public import TauCeti.Topology.Sheaves.Cech.OneVanishing
public import TauCeti.Topology.Sheaves.Cech.Pushforward
public import TauCeti.Topology.Category.TopCat.Quotient
public import TauCeti.Topology.Sheaves.PointValues
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalization sequence of a vector bundle on a glued nodal curve

Let $`d` be flag-pair gluing data whose normalization components $`X(i)` are charted spaces on a
common complex model, with glued curve
{forward_lean (ns := TauCeti.NodalGluing)}`C = NodalGluing.GluedCurve d` and normalization map
$`\nu : \Sigma i, X i \to C`. Let $`V` be a holomorphic vector bundle on the normalization, and at
each flag pair $`f` let $`ev_0(f) : V(\operatorname{fstPoint}(d, f)) \to T(f)` and
$`ev_1(f) : V(\operatorname{sndPoint}(d, f)) \to T(f)` be linear maps of its fibres at the two
branches into a common vector space $`T(f)`. For the pullback $`u^* TM` of the tangent bundle along
a map $`u` of the normalization which takes equal values at the two points of every flag pair,
$`T(f)` is the tangent space of $`M` at the image of the node and $`ev_0 f`, $`ev_1 f` are
identities.

The sections of $`V` on the nodal curve are the holomorphic sections on the components whose values
at the two branches of every node agree after $`ev_0` and $`ev_1`. They form a sheaf on $`C`, the
*sheaf of nodal sections*
({forward (full := TauCeti.NodalGluing.nodalSectionSheaf)}`NodalGluing.nodalSectionSheaf`), which
sits in the normalization sequence

$`0 \to \mathcal{V}_C \to \nu_* \mathcal{V} \to \bigoplus_f T(f)_{\operatorname{node}(f)}`,

whose last map sends a section $`s` of $`\nu_* \mathcal{V}` over $`U` to the differences
$`ev_0(f, s(\operatorname{fstPoint}(d, f))) - ev_1(f, s(\operatorname{sndPoint}(d, f)))` at the
nodes in $`U` ({forward (full := TauCeti.NodalGluing.nodeDifference)}`NodalGluing.nodeDifference`).
The last term is the direct sum of the skyscraper sheaves at the nodes, whose sections over $`U` are
the families of vectors of $`T(f)` indexed by the nodes in $`U`
({forward (full := TauCeti.NodalGluing.nodeValueSheaf)}`NodalGluing.nodeValueSheaf`).

* {forward (full := TauCeti.NodalGluing.normalizationSequence_exact)}`NodalGluing.normalizationSequence_exact`:
  the normalization sequence is exact, and its first map is a monomorphism.
* {forward (full := TauCeti.NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf)}`NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf`:
  if $`H^1(\Sigma i, X i, \mathcal{V}) = 0` and the node differences of global sections of
  $`\nu_* \mathcal{V}` take every value, then $`H^1(C, \mathcal{V}_C) = 0`. This is
  {name}`TauCeti.Topology.isZero_cechCohomology_one_of_exact` applied to the normalization sequence,
  with $`H^1(C, \nu_* \mathcal{V}) = 0` from
  {name}`TauCeti.Topology.isZero_cechCohomology_one_pushforward`.
* {forward (full := TauCeti.NodalGluing.nodeDifference_app_top_surjective_of_card_add_one_le)}`NodalGluing.nodeDifference_app_top_surjective_of_card_add_one_le`:
  on a connected curve with fewer nodes than components, whose dual graph
  ({name (full := TauCeti.NodalGluing.dualGraph)}`NodalGluing.dualGraph`) is then a tree, as for a
  nodal curve of arithmetic genus $`0`, the node differences of global sections take every value as
  soon as the global sections of $`V` on the normalization take every value at each branch of each
  node. The components are open in the normalization, so sections may be chosen independently on
  each of them and glued, and the twisted coboundary of a tree is onto
  ({name}`TauCeti.DualGraph.twistedCoboundary_surjective_of_firstBetti_eq_zero`).
* {forward (full := TauCeti.NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le)}`NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le`:
  the two combined, $`H^1(C, \mathcal{V}_C) = 0` on such a curve.
* {forward (full := TauCeti.NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_components)}`NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_components`:
  the same with its hypotheses read on the components $`X(i)`, for the pullbacks $`\iota_i^* V` of
  $`V` along the inclusions $`\iota_i`, given by {name}`Sigma.mk` applied to $`i`:
  $`H^1(X i, \iota_i^* V) = 0` for every $`i`, global sections of $`\iota_i^* V` taking every value
  at each branch point of $`X(i)`, and $`ev_0`, $`ev_1` onto
  ({name}`TauCeti.isZero_holomorphicSectionCechCohomology_one_sigma`,
  {name}`TauCeti.holomorphicSectionSheaf.sectionEval_surjective_sigma`).

For a genus-zero stable map $`u` into $`M`, with $`V = u^* TM`, this is the step in the proof of
Lemma 10 of Fulton–Pandharipande from the components to the nodal curve: $`H^1(C, u^* TM) = 0`
follows from $`H^1 = 0` on each component, hence on the normalization, their disjoint union, and
from the global generation of $`u^* TM` on the components, which makes the node differences onto.

The last section sets up the same sequence for an arbitrary presheaf of modules $`\mathcal{G}` on
the normalization, over any ring and in any universe, with value maps
$`e_1(f) : \mathcal{G}_{\operatorname{fstPoint}(d, f)} \to T(f)` and
$`e_2(f) : \mathcal{G}_{\operatorname{sndPoint}(d, f)} \to T(f)` on the stalks at the two branches
of each node. Its last term is the sheaf of values at the nodes
$`\operatorname{pointValuesPresheaf}(\operatorname{nodeOfFlag}(d), T)`, and its first term
$`\mathcal{G}_C` is the kernel of the branch difference.

* {forward (full := TauCeti.NodalGluing.stalkNodeDifference)}`NodalGluing.stalkNodeDifference`: the
  morphism $`\nu_* \mathcal{G} \to \prod_{\text{nodes}} T_{\text{node}}`, the difference of the
  values on the two branches of every node.
* {forward (full := TauCeti.NodalGluing.stalkNodeDifference_app_eq_zero_iff)}`NodalGluing.stalkNodeDifference_app_eq_zero_iff`,
  {forward (full := TauCeti.NodalGluing.mem_range_kernel_ι_stalkNodeDifference_app_iff)}`NodalGluing.mem_range_kernel_ι_stalkNodeDifference_app_iff`,
  {forward (full := TauCeti.NodalGluing.kernel_ι_stalkNodeDifference_app_injective)}`NodalGluing.kernel_ι_stalkNodeDifference_app_injective`:
  the sections of the kernel $`\mathcal{G}_C` are the sections of $`\nu_* \mathcal{G}` with equal
  values on the two branches of every node.
* {forward (full := TauCeti.NodalGluing.isZero_cechCohomology_one_kernel_stalkNodeDifference)}`NodalGluing.isZero_cechCohomology_one_kernel_stalkNodeDifference`:
  if $`\mathcal{G}` is a sheaf with no degree one Čech cohomology on the normalization and every
  family of values at the nodes is the branch difference of a global section, then $`\mathcal{G}_C`
  has no degree one Čech cohomology on $`C`.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, proof of Lemma 10 (the normalization sequence of $`\mu^* T_X` on a nodal
  curve of genus zero).
* E. Arbarello, M. Cornalba and P. A. Griffiths, _Geometry of Algebraic Curves, Volume II_,
  Grundlehren der mathematischen Wissenschaften 331, Springer, 2011, Chapter X, §2, for the
  normalization sequence of a nodal curve.
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §15–§16 (Čech cohomology and its long exact sequence).
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry Manifold ContDiff

namespace TauCeti.NodalGluing

section MemMapQuotientMk

universe u

variable {ι Flag : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  (d : FlagPairData ι Flag X)

/-- The first point of a flag pair lies in the preimage of an open set of the glued curve exactly
when its node lies in the open set. -/
theorem fstPoint_mem_map_quotientMk_iff {W : Opens (_root_.TopCat.of (GluedCurve d))}
    {f : Flag} :
    fstPoint d f ∈ (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W ↔
      nodeOfFlag d f ∈ W := by
  rw [Opens.mem_map, TauCeti.TopCat.quotientMk_apply, mk_fstPoint]

/-- The second point of a flag pair lies in the preimage of an open set of the glued curve exactly
when its node lies in the open set. -/
theorem sndPoint_mem_map_quotientMk_iff {W : Opens (_root_.TopCat.of (GluedCurve d))}
    {f : Flag} :
    sndPoint d f ∈ (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W ↔
      nodeOfFlag d f ∈ W := by
  rw [Opens.mem_map, TauCeti.TopCat.quotientMk_apply, mk_sndPoint]

end MemMapQuotientMk

variable {ι Flag : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] (d : FlagPairData ι Flag X)

/-! ### The values at the nodes -/

section NodeValue

variable (T : Flag → Type) [∀ f, AddCommGroup (T f)] [∀ f, Module ℂ (T f)]

/-- The presheaf of values at the nodes: its sections over $`U` are the families of vectors
$`t f \in T f` indexed by the flag pairs $`f` whose node lies in $`U`, and restriction forgets the
nodes outside the smaller open set. It is the direct sum over the nodes of the skyscraper sheaves
with values $`T(f)`. -/
@[expose] def nodeValuePresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) where
  obj U := ModuleCat.of ℂ (∀ f : {f // nodeOfFlag d f ∈ unop U}, T f)
  map {U W} h := ModuleCat.ofHom
    { toFun t f := t ⟨f.val, leOfHom h.unop f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Restriction of values at the nodes forgets the nodes outside the smaller open set. -/
@[simp]
theorem nodeValuePresheaf_map_apply {U W : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ} (h : U ⟶ W)
    (t : ∀ f : {f // nodeOfFlag d f ∈ unop U}, T f) (f : {f // nodeOfFlag d f ∈ unop W}) :
    (nodeValuePresheaf d T).map h t f = t ⟨f.val, leOfHom h.unop f.property⟩ := (rfl)

/-- The values at the nodes form a sheaf: compatible families on a cover glue uniquely. -/
theorem isSheaf_nodeValuePresheaf : (nodeValuePresheaf d T).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ U s hs ↦ ?_
  have hpt : ∀ i j (f : Flag) (hi : nodeOfFlag d f ∈ U i) (hj : nodeOfFlag d f ∈ U j),
      s i ⟨f, hi⟩ = s j ⟨f, hj⟩ := fun i j f hi hj ↦
    congrFun (hs i j) (⟨f, hi, hj⟩ : {f // nodeOfFlag d f ∈ U i ⊓ U j})
  choose c hc using fun f : {f // nodeOfFlag d f ∈ iSup U} ↦ Opens.mem_iSup.1 f.property
  refine ⟨fun f ↦ s (c f) ⟨f.val, hc f⟩, fun i ↦ funext fun f ↦ hpt _ _ _ _ _, fun t ht ↦ ?_⟩
  funext f
  exact congrFun (ht (c f)) ⟨f.val, hc f⟩

/-- The sheaf of values at the nodes, the direct sum over the nodes of the skyscraper sheaves with
values $`T(f)`. -/
@[expose] def nodeValueSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) :=
  ⟨nodeValuePresheaf d T, isSheaf_nodeValuePresheaf d T⟩

end NodeValue

/-! ### The normalization sequence -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [∀ i, ChartedSpace H (X i)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : (Σ i, X i) → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  {T : Flag → Type} [∀ f, AddCommGroup (T f)] [∀ f, Module ℂ (T f)]
  (ev₀ : ∀ f, V (fstPoint d f) →ₗ[ℂ] T f) (ev₁ : ∀ f, V (sndPoint d f) →ₗ[ℂ] T f)

/-- *The node differences.* The morphism from the direct image $`\nu_* \mathcal{V}` of the sheaf of
holomorphic sections of {lean}`V` on the normalization to the values at the nodes, sending a section
$`s` over the preimage of $`U` to the differences
$`ev_0(f, s(\operatorname{fstPoint}(d, f))) - ev_1(f, s(\operatorname{sndPoint}(d, f)))` at the
nodes of $`U`. -/
def nodeDifference :
    TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj ⟶
      nodeValuePresheaf d T where
  app U := ModuleCat.ofHom
    { toFun s f :=
        ev₀ f.val (s ⟨fstPoint d f.val, (fstPoint_mem_map_quotientMk_iff d).2 f.property⟩) -
          ev₁ f.val (s ⟨sndPoint d f.val, (sndPoint_mem_map_quotientMk_iff d).2 f.property⟩)
      map_add' s t := funext fun f ↦ by
        simp only [holomorphicSectionSheaf.add_apply, map_add, Pi.add_apply]
        abel
      map_smul' c s := funext fun f ↦ by
        simp only [holomorphicSectionSheaf.smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply,
          smul_sub] }
  naturality _ _ h := by
    ext s
    funext f
    exact congrArg₂ (fun a b ↦ ev₀ f.val a - ev₁ f.val b) (holomorphicSectionSheaf.map_apply _ s _)
      (holomorphicSectionSheaf.map_apply _ s _)

/-- The node difference of a section at a node is the difference of its values at the two
branches, read in {lean}`T f`. -/
theorem nodeDifference_app_apply (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ)
    (s : (holomorphicSectionSheaf I F V).obj.obj
      (op ((Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj (unop U))))
    (f : {f // nodeOfFlag d f ∈ unop U}) :
    (nodeDifference d I F V ev₀ ev₁).app U s f =
      ev₀ f.val (s ⟨fstPoint d f.val, (fstPoint_mem_map_quotientMk_iff d).2 f.property⟩) -
        ev₁ f.val (s ⟨sndPoint d f.val, (sndPoint_mem_map_quotientMk_iff d).2 f.property⟩) := (rfl)

/-- The presheaf of nodal sections of {lean}`V`: over $`U`, the holomorphic sections of {lean}`V`
over the preimage of $`U` in the normalization whose values at the two branches of every node of
$`U` agree after {lean}`ev₀` and {lean}`ev₁`, the kernel of the node differences. -/
@[expose] def nodalSectionPresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d))
    where
  obj U := ModuleCat.of ℂ (LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom)
  map {U W} h := ModuleCat.ofHom <| LinearMap.restrict
      ((TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj).map h).hom
      fun s hs ↦ by
        rw [LinearMap.mem_ker] at hs ⊢
        rw [← ModuleCat.comp_apply, (nodeDifference d I F V ev₀ ev₁).naturality,
          ModuleCat.comp_apply, hs, map_zero]
  map_id _ := by
    ext s
    exact holomorphicSectionSheaf.ext fun x ↦ holomorphicSectionSheaf.map_apply _ s.val x
  map_comp g g' := by
    ext s
    refine holomorphicSectionSheaf.ext fun x ↦ ?_
    let q := TopCat.quotientMk (gluedRelSetoid d)
    exact (holomorphicSectionSheaf.map_apply ((Opens.map q).op.map (g ≫ g')) s.val x).trans
      ((holomorphicSectionSheaf.map_apply ((Opens.map q).op.map g) s.val _).symm.trans
        (holomorphicSectionSheaf.map_apply ((Opens.map q).op.map g') _ x).symm)

/-- Restriction of nodal sections restricts the underlying sections of $`\nu_* \mathcal{V}`. -/
@[simp]
theorem nodalSectionPresheaf_map_apply {U W : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ} (h : U ⟶ W)
    (s : LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom) :
    ((nodalSectionPresheaf d I F V ev₀ ev₁).map h s).val =
      (TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj).map h s.val :=
  (rfl)

variable {d I F V ev₀ ev₁} in
/-- *Nodal sections.* A holomorphic section of {lean}`V` over the preimage of {lean}`U` is a nodal
section exactly when its values at the two branches of every node of {lean}`U` agree after
{lean}`ev₀` and {lean}`ev₁`. -/
theorem mem_ker_nodeDifference_app_iff {U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ}
    {s : (holomorphicSectionSheaf I F V).obj.obj
      (op ((Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj (unop U)))} :
    s ∈ LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ unop U),
        ev₀ f (s ⟨fstPoint d f, (fstPoint_mem_map_quotientMk_iff d).2 hf⟩) =
          ev₁ f (s ⟨sndPoint d f, (sndPoint_mem_map_quotientMk_iff d).2 hf⟩) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h f hf ↦ sub_eq_zero.1 (congrFun h ⟨f, hf⟩), fun h ↦ funext fun f ↦ ?_⟩
  exact sub_eq_zero.2 (h f.val f.property)

/-- The inclusion of the nodal sections into the direct image of the sections on the
normalization. -/
def nodalSectionι :
    nodalSectionPresheaf d I F V ev₀ ev₁ ⟶
      TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj where
  app U := ModuleCat.ofHom (LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom).subtype
  naturality _ _ _ := rfl

/-- The inclusion of the nodal sections forgets that a section matches at the nodes. -/
theorem nodalSectionι_app_apply (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ)
    (s : LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom) :
    (nodalSectionι d I F V ev₀ ev₁).app U s = s.val := (rfl)

/-- The node differences of nodal sections vanish. -/
@[reassoc (attr := simp)]
theorem nodalSectionι_comp_nodeDifference :
    nodalSectionι d I F V ev₀ ev₁ ≫ nodeDifference d I F V ev₀ ev₁ = 0 :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ s.property

/-- The nodal sections of {lean}`V` form a sheaf on the glued curve. -/
theorem isSheaf_nodalSectionPresheaf : (nodalSectionPresheaf d I F V ev₀ ev₁).IsSheaf :=
  TopCat.isSheaf_of_isLimit (parallelPair (nodeDifference d I F V ev₀ ev₁) 0)
    (fun j ↦ match j with
      | .zero => TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (holomorphicSectionSheaf I F V).property
      | .one => isSheaf_nodeValuePresheaf d T)
    (c := KernelFork.ofι _ (nodalSectionι_comp_nodeDifference d I F V ev₀ ev₁))
    (evaluationJointlyReflectsLimits _ fun U ↦
      (isLimitMapConeForkEquiv' ((evaluation _ _).obj U) _).symm (ModuleCat.kernelIsLimit _))

/-- *The sheaf of nodal sections* of {lean}`V` on the glued curve: holomorphic sections of {lean}`V`
on the components whose values at the two branches of every node agree after {lean}`ev₀` and
{lean}`ev₁`. For the pullback $`u^* TM` of a tangent bundle, with identities at the nodes, it is the
sheaf of sections of $`u^* TM` on the nodal curve. -/
@[expose] def nodalSectionSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) :=
  ⟨nodalSectionPresheaf d I F V ev₀ ev₁, isSheaf_nodalSectionPresheaf d I F V ev₀ ev₁⟩

/-- *The normalization sequence*
$`0 \to \mathcal{V}_C \to \nu_* \mathcal{V} \to \bigoplus_f T(f)_{\operatorname{node}(f)}` of the
nodal sections of {lean}`V`. -/
@[expose] def normalizationSequence :
    ShortComplex ((Opens (TopCat.of (GluedCurve d)))ᵒᵖ ⥤ ModuleCat.{0} ℂ) :=
  ShortComplex.mk _ _ (nodalSectionι_comp_nodeDifference d I F V ev₀ ev₁)

/-- The first map of the normalization sequence is the inclusion of the nodal sections. -/
@[simp]
theorem normalizationSequence_f :
    (normalizationSequence d I F V ev₀ ev₁).f = nodalSectionι d I F V ev₀ ev₁ := (rfl)

/-- The second map of the normalization sequence is the node difference. -/
@[simp]
theorem normalizationSequence_g :
    (normalizationSequence d I F V ev₀ ev₁).g = nodeDifference d I F V ev₀ ev₁ := (rfl)

/-- The first map of the normalization sequence is a monomorphism. -/
instance mono_normalizationSequence_f : Mono (normalizationSequence d I F V ev₀ ev₁).f :=
  have (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ) :
      Mono ((normalizationSequence d I F V ev₀ ev₁).f.app U) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  NatTrans.mono_of_mono_app _

/-- *The normalization sequence is exact*: a section of $`\nu_* \mathcal{V}` with vanishing node
differences is a nodal section. -/
theorem normalizationSequence_exact : (normalizationSequence d I F V ev₀ ev₁).Exact := by
  refine ShortComplex.exact_of_forall_evaluation _ fun U ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun s hs ↦ ⟨⟨s, hs⟩, rfl⟩

/-- *$`H^1` of the nodal sections.* If the sheaf of holomorphic sections of {lean}`V` on the
normalization has vanishing first Čech cohomology and the node differences of its global sections
take every value, then the sheaf of nodal sections of {lean}`V` on the glued curve has vanishing
first Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf
    (hV : IsZero ((Topology.cechCohomology (TopCat.of (Σ i, X i)) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicSectionSheaf I F V).obj))
    (hsurj : Function.Surjective ((nodeDifference d I F V ev₀ ev₁).app (op ⊤))) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  Topology.isZero_cechCohomology_one_of_exact (normalizationSequence d I F V ev₀ ev₁)
    (normalizationSequence_exact d I F V ev₀ ev₁)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (holomorphicSectionSheaf I F V).property)
    (isSheaf_nodeValuePresheaf d T) hsurj
    (Topology.isZero_cechCohomology_one_pushforward _ _ hV)

/-! ### Curves of arithmetic genus zero -/

section GenusZero

variable [Fintype ι] [Fintype Flag] [∀ i, ConnectedSpace (X i)] [ConnectedSpace (GluedCurve d)]

/-- *Node differences on a curve of genus zero.* Suppose that there are fewer nodes than components,
so that the dual graph of the connected curve is a tree, as for a nodal curve of arithmetic genus
$`0` with components of genus $`0`, and that the global holomorphic sections of {lean}`V` on the
normalization take every value at each branch of each node, after {lean}`ev₀` and {lean}`ev₁`. Then
the node differences of global sections of $`\nu_* \mathcal{V}` take every value. -/
theorem nodeDifference_app_top_surjective_of_card_add_one_le
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (h₀ : ∀ f, Function.Surjective
      (ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) trivial))
    (h₁ : ∀ f, Function.Surjective
      (ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) trivial)) :
    Function.Surjective ((nodeDifference d I F V ev₀ ev₁).app (op ⊤)) := by
  classical
  -- the dual graph, with the genera and marks it carries chosen arbitrarily, is a tree
  let m : Marking d Empty := ⟨Empty.elim, fun a ↦ a.elim, fun a ↦ a.elim⟩
  have hG' : (dualGraph (fun _ ↦ 0) m).firstBetti = 0 := by
    rw [DualGraph.firstBetti_def]
    exact Nat.sub_eq_zero_of_le hG
  let ev (f : Flag) : Fin 2 → (holomorphicSectionSheaf I F V).obj.obj (op ⊤) →ₗ[ℂ] T f
    | 0 => ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) (Opens.mem_top _)
    | 1 => ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) (Opens.mem_top _)
  have hev (f : Flag) : ∀ k, Function.Surjective (ev f k)
    | 0 => h₀ f
    | 1 => h₁ f
  intro y
  obtain ⟨a, ha⟩ := (dualGraph (fun _ ↦ 0) m).twistedCoboundary_surjective_of_firstBetti_eq_zero
    (A := fun _ ↦ (holomorphicSectionSheaf I F V).obj.obj (op ⊤)) hG' ev hev
    (fun f ↦ y ⟨f, trivial⟩)
  -- the section `a i` on the open copy `W i` of the component `i`
  let W (i : ι) : Opens (TopCat.of (Σ i, X i)) := ⟨Set.range (Sigma.mk i), isOpen_range_sigmaMk⟩
  let b (i : ι) := (holomorphicSectionSheaf I F V).obj.map (homOfLE (le_top : W i ≤ ⊤)).op (a i)
  have hpt (i j : ι) (x : Σ i, X i) (hi : x ∈ W i) (hj : x ∈ W j) :
      b i ⟨x, hi⟩ = b j ⟨x, hj⟩ := by
    obtain ⟨x, rfl⟩ := hi
    obtain ⟨x', hx'⟩ := hj
    obtain rfl : j = i := congrArg Sigma.fst hx'
    rfl
  obtain ⟨t, ht⟩ := holomorphicSectionSheaf.exists_gluing_of_le W b hpt
    (W := (Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj ⊤)
    fun x _ ↦ Opens.mem_iSup.2 ⟨x.1, x.2, rfl⟩
  refine ⟨t, funext fun f ↦ ?_⟩
  rw [nodeDifference_app_apply,
    ht (d.fst f.val) (fstPoint d f.val) _ ⟨d.fstPt f.val, (fstPoint_def d f.val).symm⟩,
    ht (d.snd f.val) (sndPoint d f.val) _ ⟨d.sndPt f.val, (sndPoint_def d f.val).symm⟩]
  have h := congrFun ha f.val
  rw [DualGraph.twistedCoboundary_apply, endpoint_dualGraph_zero, endpoint_dualGraph_one] at h
  simp only [ev, LinearMap.comp_apply] at h
  rw [holomorphicSectionSheaf.sectionEval_apply, holomorphicSectionSheaf.sectionEval_apply] at h
  simpa only [b, holomorphicSectionSheaf.map_apply] using h

/-- *$`H^1` of the nodal sections on a curve of genus zero.* If there are fewer nodes than
components, so that the dual graph of the connected curve is a tree, the sheaf of holomorphic
sections of {lean}`V` on the normalization has vanishing first Čech cohomology, and its global
sections take every value at each branch of each node after {lean}`ev₀` and {lean}`ev₁`, then the
sheaf of nodal sections of {lean}`V` has vanishing first Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (hV : IsZero ((Topology.cechCohomology (TopCat.of (Σ i, X i)) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicSectionSheaf I F V).obj))
    (h₀ : ∀ f, Function.Surjective
      (ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) trivial))
    (h₁ : ∀ f, Function.Surjective
      (ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) trivial)) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  isZero_cechCohomology_one_nodalSectionSheaf d I F V ev₀ ev₁ hV
    (nodeDifference_app_top_surjective_of_card_add_one_le d I F V ev₀ ev₁ hG h₀ h₁)

/-- *$`H^1` of the nodal sections on a curve of genus zero, from the components.* Let $`\iota_i^* V`
be the pullback of {lean}`V` to the component $`X(i)` along the inclusion $`\iota_i`, given by
{name}`Sigma.mk` applied to $`i`. Suppose that there are fewer nodes than components, so that the
dual graph of the connected curve is a tree, that $`H^1(X i, \iota_i^* V) = 0` for every component,
that at each branch point of each node the global holomorphic sections of the pullback to its
component take every value, and that {lean}`ev₀` and {lean}`ev₁` are onto. Then the sheaf of nodal
sections of {lean}`V` has vanishing first Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf_of_components
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (hV : ∀ i, IsZero (holomorphicSectionCechCohomology I F
      ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) 1))
    (h₀ : ∀ f, Function.Surjective (holomorphicSectionSheaf.sectionEval I F
      ((ContinuousMap.sigmaMk (fstPoint d f).fst : X (fstPoint d f).fst → Σ i, X i) *ᵖ V) ⊤
        (fstPoint d f).snd trivial))
    (h₁ : ∀ f, Function.Surjective (holomorphicSectionSheaf.sectionEval I F
      ((ContinuousMap.sigmaMk (sndPoint d f).fst : X (sndPoint d f).fst → Σ i, X i) *ᵖ V) ⊤
        (sndPoint d f).snd trivial))
    (hev₀ : ∀ f, Function.Surjective (ev₀ f)) (hev₁ : ∀ f, Function.Surjective (ev₁ f)) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le d I F V ev₀ ev₁ hG
    (isZero_holomorphicSectionCechCohomology_one_sigma I F V hV)
    (fun f ↦ (hev₀ f).comp (holomorphicSectionSheaf.sectionEval_surjective_sigma I F V (h₀ f)))
    (fun f ↦ (hev₁ f).comp (holomorphicSectionSheaf.sectionEval_surjective_sigma I F V (h₁ f)))

end GenusZero

end TauCeti.NodalGluing

/-! ### The normalization sequence of a sheaf on the normalization -/

section StalkValues

open TauCeti.Topology

universe u

namespace TauCeti.NodalGluing

variable {R : Type u} [Ring R] {ι Flag : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  (d : FlagPairData ι Flag X)

variable (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) (_root_.TopCat.of (Σ i, X i)))
  {T : Flag → ModuleCat.{u} R} (e₁ : ∀ f, G.stalk (fstPoint d f) ⟶ T f)
  (e₂ : ∀ f, G.stalk (sndPoint d f) ⟶ T f)

/-- The *difference of the branch values at the nodes*, the morphism
$`\nu_* \mathcal{G} \to \prod_{\text{nodes}} T_{\text{node}}` of the normalization sequence of the
glued curve. It sends a section $`s` of $`\mathcal{G}` over the preimage of an open set $`W` of the
glued curve to the family
$`e_1(f, s_{\operatorname{fstPoint}(d, f)}) - e_2(f, s_{\operatorname{sndPoint}(d, f)})` indexed by
the flag pairs $`f` whose node lies in $`W`, where $`e_1 f` and $`e_2 f` are the value maps of
$`\mathcal{G}` at the two branches of the node of $`f`. -/
def stalkNodeDifference :
    (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).op ⋙ G ⟶
      pointValuesPresheaf (nodeOfFlag d) T :=
  -- the value maps of `ν_* 𝒢` at a node: pass to the stalks of `𝒢` at its two branches through
  -- the equalities `ν (fstPoint d f) = nodeOfFlag d f` and `ν (sndPoint d f) = nodeOfFlag d f`
  pointValuesPresheaf.lift
    ((_root_.TopCat.Presheaf.pushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj G)
    fun f ↦
      _root_.TopCat.Presheaf.stalkSpecializes _
          (specializes_of_eq ((TauCeti.TopCat.quotientMk_apply _ _).trans (mk_fstPoint d f))) ≫
          G.stalkPushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) (fstPoint d f) ≫
            e₁ f -
        _root_.TopCat.Presheaf.stalkSpecializes _
          (specializes_of_eq ((TauCeti.TopCat.quotientMk_apply _ _).trans (mk_sndPoint d f))) ≫
          G.stalkPushforward _ (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) (sndPoint d f) ≫
            e₂ f

/-- The difference of the branch values of a section at a node it covers. Not a {tactic}`simp`
lemma: the type of the coercion on its left-hand side contains {name}`Functor.comp_obj`, which
{tactic}`simp` rewrites first. -/
theorem stalkNodeDifference_app_apply {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop)))
    (f : {f // nodeOfFlag d f ∈ W.unop}) :
    ((stalkNodeDifference d G e₁ e₂).app W s : (f : {f // nodeOfFlag d f ∈ W.unop}) → T f) f =
      e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 f.property) s) -
        e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 f.property) s) := by
  -- the germ at the node, transported to a branch and pulled back along `ν`, is the germ of `𝒢`
  -- at that branch
  rw [stalkNodeDifference, pointValuesPresheaf.lift_app_apply]
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ← ConcreteCategory.comp_apply,
    _root_.TopCat.Presheaf.germ_stalkSpecializes_assoc]
  rw [_root_.TopCat.Presheaf.stalkPushforward_germ_assoc,
    _root_.TopCat.Presheaf.stalkPushforward_germ_assoc]

/-- *The kernel of the normalization sequence.* A section of $`\nu_* \mathcal{G}` over an open set
of the glued curve lies in the kernel of the difference of branch values exactly when its values on
the two branches of every node in the open set agree. -/
theorem stalkNodeDifference_app_eq_zero_iff
    {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop))) :
    (stalkNodeDifference d G e₁ e₂).app W s = 0 ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ W.unop),
        e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 hf) s) =
          e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 hf) s) := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ pointValuesPresheaf_ext fun f ↦ ?_⟩
  · rw [← sub_eq_zero, ← stalkNodeDifference_app_apply d G e₁ e₂ s ⟨f, hf⟩, h,
      pointValuesPresheaf_zero_apply]
  · rw [stalkNodeDifference_app_apply, h f f.property, sub_self, pointValuesPresheaf_zero_apply]

/-- The sections of the kernel $`\mathcal{G}_C` of the normalization sequence over an open set of
the glued curve are sections of $`\nu_* \mathcal{G}`: the inclusion of the kernel is injective on
sections. -/
theorem kernel_ι_stalkNodeDifference_app_injective
    (W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ) :
    Function.Injective ((kernel.ι (stalkNodeDifference d G e₁ e₂)).app W) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- *The sections of the kernel of the normalization sequence.* A section of $`\nu_* \mathcal{G}`
over an open set of the glued curve comes from a section of the kernel $`\mathcal{G}_C` exactly when
its values on the two branches of every node in the open set agree. -/
theorem mem_range_kernel_ι_stalkNodeDifference_app_iff
    {W : (Opens (_root_.TopCat.of (GluedCurve d)))ᵒᵖ}
    (s : G.obj (op ((Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).obj W.unop))) :
    s ∈ Set.range ((kernel.ι (stalkNodeDifference d G e₁ e₂)).app W) ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ W.unop),
        e₁ f (G.germ _ (fstPoint d f) ((fstPoint_mem_map_quotientMk_iff d).2 hf) s) =
          e₂ f (G.germ _ (sndPoint d f) ((sndPoint_mem_map_quotientMk_iff d).2 hf) s) := by
  -- kernels of presheaves are computed on sections
  rw [← stalkNodeDifference_app_eq_zero_iff]
  refine ⟨?_,
    ((evaluation _ _).obj W).exists_map_kernel_ι_eq (stalkNodeDifference d G e₁ e₂) s⟩
  rintro ⟨y, rfl⟩
  exact ((evaluation _ _).obj W).map_map_apply_eq_zero (kernel.condition _) y

/-- *Prescribing the differences at the nodes.* If every family of values at the nodes is the
difference of the branch values of a global section of $`\mathcal{G}`, then the difference of branch
values is surjective on global sections of $`\nu_* \mathcal{G}`. -/
theorem stalkNodeDifference_app_top_surjective
    (hsurj : ∀ t : (f : Flag) → T f, ∃ s : G.obj (op ⊤), ∀ f,
      e₁ f (G.germ ⊤ (fstPoint d f) trivial s) - e₂ f (G.germ ⊤ (sndPoint d f) trivial s) = t f) :
    Function.Surjective ((stalkNodeDifference d G e₁ e₂).app (op ⊤)) := by
  intro t
  obtain ⟨s, hs⟩ := hsurj fun f ↦ t ⟨f, trivial⟩
  refine ⟨G.map (homOfLE le_top).op s, pointValuesPresheaf_ext fun f ↦ ?_⟩
  rw [stalkNodeDifference_app_apply, _root_.TopCat.Presheaf.germ_res_apply,
    _root_.TopCat.Presheaf.germ_res_apply]
  exact hs f

/-- *$`H^1` of a glued curve from its normalization.* Let $`\mathcal{G}` be a sheaf of modules on
the normalization {lean}`Σ i, X i` of a glued nodal curve $`C`, with value maps $`e_1 f` and
$`e_2 f` at the two branches of the node of each flag pair $`f`. If $`\mathcal{G}` has no degree one
Čech cohomology, and every family of values at the nodes is the difference of the branch values of a
global section of $`\mathcal{G}`, then the sheaf of sections of $`\nu_* \mathcal{G}` with equal
values on the two branches of every node, the kernel of
{name}`TauCeti.NodalGluing.stalkNodeDifference`, has no degree one Čech cohomology on $`C`. -/
theorem isZero_cechCohomology_one_kernel_stalkNodeDifference
    (G : _root_.TopCat.Sheaf (ModuleCat.{u} R) (_root_.TopCat.of (Σ i, X i)))
    (e₁ : ∀ f, G.presheaf.stalk (fstPoint d f) ⟶ T f)
    (e₂ : ∀ f, G.presheaf.stalk (sndPoint d f) ⟶ T f)
    (hG : IsZero ((cechCohomology (_root_.TopCat.of (Σ i, X i)) (ModuleCat.{u} R) 1).obj G.obj))
    (hsurj : ∀ t : (f : Flag) → T f, ∃ s : G.obj.obj (op ⊤), ∀ f,
      e₁ f (G.presheaf.germ ⊤ (fstPoint d f) trivial s) -
        e₂ f (G.presheaf.germ ⊤ (sndPoint d f) trivial s) = t f) :
    IsZero ((cechCohomology (_root_.TopCat.of (GluedCurve d)) (ModuleCat.{u} R) 1).obj
      (kernel (stalkNodeDifference d G.presheaf e₁ e₂))) := by
  -- `ν_* 𝒢` is a sheaf without degree one Čech cohomology, and `stalkNodeDifference` is onto on
  -- global sections. The result is elaborated before it is compared with the goal: elaborating
  -- it against the goal unifies the kernels before their arguments are known, which is slow.
  have h := isZero_cechCohomology_one_kernel_of_surjective
    (G := (Opens.map (TauCeti.TopCat.quotientMk (gluedRelSetoid d))).op ⋙ G.presheaf)
    (_root_.TopCat.Sheaf.pushforward_sheaf_of_sheaf
      (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) G.property)
    (isSheaf_pointValuesPresheaf (nodeOfFlag d) T) (stalkNodeDifference d G.presheaf e₁ e₂)
    (isZero_cechCohomology_one_pushforward G (TauCeti.TopCat.quotientMk (gluedRelSetoid d)) hG)
    (stalkNodeDifference_app_top_surjective d G.presheaf e₁ e₂ hsurj)
  exact h

end TauCeti.NodalGluing

end StalkValues
