/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Attach
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Analysis.Normed.Module.Ball.Radial.Push
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.ContinuousMap.Sigma
import TauCeti.Topology.Homotopy.Sigma
import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# Attaching disc bundles

Let $`E \to B` be a real vector bundle with a fibre gauge $`\rho` ({name}`TauCeti.IsFiberGauge`): a
continuous function on the total space, positively homogeneous on each fibre and positive off the
zero section, such as a fibre norm which is continuous on the total space. Let
$`D_{\rho}(E) = \{\rho \le 1\}` and $`S_{\rho}(E) = \{\rho = 1\}` be its disc and sphere bundles
({name}`TauCeti.gaugeDiscBundle`, {name}`TauCeti.gaugeSphereBundle`). Say that a space $`Z` is
obtained from a closed subset $`X` by attaching $`D_{\rho}(E)` along $`S_{\rho}(E)` through a map of
pairs $`f : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (Z, X)` when $`f` is a closed embedding of
$`D_{\rho}(E)` into $`Z` whose image meets $`X` exactly in the image of $`S_{\rho}(E)`, and $`X`
together with the image of $`f` is all of $`Z`. Then $`f` induces isomorphisms on relative singular
homology and cohomology, with arbitrary coefficients, in every degree
({forward}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle` and
{forward}`TauCeti.isIso_singularCohomologyMap_of_attach_gaugeDiscBundle`). Together with the
comparison of the disc-sphere pair with the Thom pair
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap` and
{name}`TauCeti.isIso_singularCohomologyMap_gaugeDiscSpherePairMap`), the relative homology and
cohomology of $`(Z, X)` are those of the Thom pair $`(E, E_0)`.

The same holds for finitely many disc bundles attached at once, along closed embeddings with
pairwise disjoint images, the bundles having possibly different bases, ranks and gauges: the
relative homology of $`(Z, X)` is the coproduct of the relative homologies of the disc-sphere pairs
({forward}`TauCeti.isColimitCofanSingularHomologyOfAttachGaugeDiscBundle`), and its relative
cohomology is their product
({forward}`TauCeti.isLimitFanSingularCohomologyOfAttachGaugeDiscBundle`), the structure maps being
induced by the attaching maps.

This is how attachments of disc bundles are seen by homology. For instance, crossing a critical
level of a Morse–Bott function attaches, up to homotopy, the negative disc bundle of each critical
submanifold on the level to the sublevel below it. The critical submanifolds on one level may have
different dimensions and indices, so their negative normal bundles have different bases and ranks;
with $`X` the lower sublevel and $`Z` its union with the attached disc bundles, the relative
homology of the attachment is the sum over the critical submanifolds of the relative homologies of
their disc-sphere pairs, which are those of the Thom pairs of the negative normal bundles. There
each attached disc bundle is cut out by the normal Hessian,
$`\{-\tfrac{1}{2} \operatorname{Hess}(v, v) \le \varepsilon\}`, which is the disc bundle of the
gauge $`v \mapsto \sqrt{-\operatorname{Hess}(v, v) / (2\varepsilon)}` rather than the unit disc
bundle of a norm carried by the fibres. The unit disc bundle $`D(E)` of a fibre norm is the case
$`\rho v = \|v\|` ({name}`TauCeti.isFiberGauge_norm`). The rank zero case is included: there
$`S_{\rho}(E)` is empty, $`D_{\rho}(E)` is $`E` and $`Z` is the disjoint union of $`X` and a copy of
the base.

The proofs apply the comparison for attachments along a subspace with a deformation neighbourhood
({name}`TopPair.isIso_singularHomologyMap_of_attach`,
{name}`TopPair.isIso_singularCohomologyMap_of_attach`). Its neighbourhood of $`S_{\rho}(E)` in
$`D_{\rho}(E)` is the set $`D_{1/2}` of vectors of gauge greater than $`1/2`, and its deformation is
the radial push {lean}`TauCeti.radialPush (E := ℝ) 2⁻¹`, applied to the gauge in every fibre of
$`D_{\rho}(E)`: it pushes every vector of gauge at least $`1/2` out to $`S_{\rho}(E)` and doubles
the smaller ones, it fixes $`S_{\rho}(E)` and keeps $`D_{1/2}` in place. For several disc bundles
the attaching maps glue to a closed embedding of the disjoint union of the disc bundles
({name}`ContinuousMap.isClosedEmbedding_sigma`), the radial push runs on every summand, and
additivity of relative homology ({name}`TopPair.isColimitCofanSingularHomology`) and cohomology
({name (full := TauCeti.TopPair.isLimitFanSingularCohomology)}`TopPair.isLimitFanSingularCohomology`)
splits the disjoint union of the disc-sphere pairs.

The case of a space which strong deformation retracts onto a closed subset with disc bundles
attached is in {module -checked}`TauCeti.Topology.VectorBundle.Thom.Attachment.Basic`.

## Main results

* {forward}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle`: attaching the disc bundle
  of a fibre gauge along its sphere bundle induces isomorphisms
  $`H_n(D_{\rho}(E), S_{\rho}(E)) \cong H_n(Z, X)`.
* {forward}`TauCeti.isIso_singularCohomologyMap_of_attach_gaugeDiscBundle`: the same in cohomology,
  $`H^n(Z, X) \cong H^n(D_{\rho}(E), S_{\rho}(E))`.
* {forward}`TauCeti.isColimitCofanSingularHomologyOfAttachGaugeDiscBundle`: attaching finitely many
  disc bundles $`D_{\rho_a}(E_a)` along their sphere bundles with disjoint images gives
  $`H_n(Z, X) \cong \coprod_a H_n(D_{\rho_a}(E_a), S_{\rho_a}(E_a))`.
* {forward}`TauCeti.isLimitFanSingularCohomologyOfAttachGaugeDiscBundle`: the same in cohomology,
  $`H^n(Z, X) \cong \prod_a H^n(D_{\rho_a}(E_a), S_{\rho_a}(E_a))`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1, Proposition 2.22 and its proof (good pairs and excision).
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261, for the
  attachment of the negative disc bundles of several critical submanifolds on one level.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Set Topology
open scoped unitInterval

universe w v u

namespace TauCeti

/-! ### The radial push in the fibres of a disc bundle -/

section Collar

variable {B : Type w} {F : Type*} {E : B → Type w} {ρ : TotalSpace F E → ℝ}

variable (ρ) in
/-- The vectors of the disc bundle of gauge greater than $`1/2`. -/
private def outerCollar : Set (gaugeDiscBundle ρ) :=
  {v | 2⁻¹ < ρ v}

private lemma mem_outerCollar {v : gaugeDiscBundle ρ} :
    v ∈ outerCollar ρ ↔ 2⁻¹ < ρ v :=
  Iff.rfl

variable [TopologicalSpace (TotalSpace F E)]

/-- The subspace of the disc-sphere pair, as the range of its embedding, consists of the vectors of
the sphere bundle. -/
private lemma mem_range_gaugeDiscSpherePair_map {v : gaugeDiscBundle ρ} :
    v ∈ range (gaugeDiscSpherePair ρ).map ↔ (v : TotalSpace F E) ∈ gaugeSphereBundle ρ := by
  rw [TopPair.range_ofInclusion_map]
  exact mem_preimage

private lemma range_gaugeDiscSpherePair_map_subset_outerCollar :
    range (gaugeDiscSpherePair ρ).map ⊆ outerCollar ρ := fun v hv ↦ mem_outerCollar.2 (by
  rw [mem_gaugeSphereBundle.1 (mem_range_gaugeDiscSpherePair_map.1 hv)]
  norm_num)

private lemma isOpen_outerCollar (hρ : Continuous ρ) : IsOpen (outerCollar ρ) :=
  isOpen_lt continuous_const (hρ.comp continuous_subtypeVal)

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hρ : IsFiberGauge ρ)

/-- The radial push {lean}`TauCeti.radialPush (E := ℝ) 2⁻¹` applied to the gauge in every fibre of
the disc bundle: at time one it pushes every vector of gauge at least $`1/2` out to the sphere
bundle and doubles the smaller ones. -/
private def discCollar : C(I × gaugeDiscBundle ρ, gaugeDiscBundle ρ) where
  toFun p := ⟨TotalSpace.mk' F p.2.val.proj (radialPushScale 2⁻¹ p.1 (ρ p.2) • p.2.val.snd), by
    rw [mem_gaugeDiscBundle, hρ.smul_of_nonneg (radialPushScale_nonneg _ _ (hρ.nonneg _)),
      ← radialPush_eq_radialPushScale_mul _ (hρ.nonneg _)]
    exact radialPush_le_one _ (mem_gaugeDiscBundle.1 p.2.property)⟩
  continuous_toFun := by
    have hv : Continuous fun p : I × gaugeDiscBundle ρ ↦ (p.2 : TotalSpace F E) :=
      continuous_subtypeVal.comp continuous_snd
    -- The collar rescales each vector by a factor in `[0, 3]`, continuous off the zero section.
    refine Continuous.subtype_mk
      (hv.smul_totalSpace_of_norm_le (C := 3) (fun p ↦ ?_) fun p hp ↦ ?_) _
    · rw [Real.norm_of_nonneg (radialPushScale_nonneg _ _ (hρ.nonneg _))]
      exact (radialPushScale_le (by norm_num) _ _).trans_eq (by norm_num)
    · exact (continuousAt_radialPushScale _ (hρ.pos hp).ne').comp
        (continuousAt_fst.prodMk (hρ.continuous.comp hv).continuousAt)

private lemma coe_discCollar (t : I) (v : gaugeDiscBundle ρ) :
    (discCollar hρ (t, v) : TotalSpace F E) =
      TotalSpace.mk' F v.val.proj (radialPushScale 2⁻¹ t (ρ v) • v.val.snd) :=
  rfl

/-- The gauge of the collar deformation is the radial push of the gauge. -/
private lemma apply_discCollar (t : I) (v : gaugeDiscBundle ρ) :
    ρ (discCollar hρ (t, v)) = radialPush (2⁻¹ : ℝ) t (ρ v) := by
  rw [coe_discCollar, hρ.smul_of_nonneg (radialPushScale_nonneg _ t (hρ.nonneg _)),
    radialPush_eq_radialPushScale_mul t (hρ.nonneg _)]

/-- The collar deformation keeps the outer collar in place at every time. -/
private lemma discCollar_mem_outerCollar (t : I) {v : gaugeDiscBundle ρ} (hv : v ∈ outerCollar ρ) :
    discCollar hρ (t, v) ∈ outerCollar ρ := by
  rw [mem_outerCollar, apply_discCollar hρ]
  exact hv.trans_le
    (le_radialPush (by norm_num) (by norm_num) t (hρ.nonneg _) (mem_gaugeDiscBundle.1 v.property))

/-- At time one the collar deformation pushes the outer collar onto the sphere bundle. -/
private lemma discCollar_one_mem_range {v : gaugeDiscBundle ρ} (hv : v ∈ outerCollar ρ) :
    discCollar hρ (1, v) ∈ range (gaugeDiscSpherePair ρ).map := by
  rw [mem_range_gaugeDiscSpherePair_map, mem_gaugeSphereBundle, apply_discCollar hρ]
  exact radialPush_one_eq_one (by norm_num) hv.le

/-- The collar deformation fixes the sphere bundle at every time. -/
private lemma discCollar_of_mem_range (t : I) {v : gaugeDiscBundle ρ}
    (hv : v ∈ range (gaugeDiscSpherePair ρ).map) : discCollar hρ (t, v) = v := by
  apply Subtype.ext
  rw [coe_discCollar, mem_gaugeSphereBundle.1 (mem_range_gaugeDiscSpherePair_map.1 hv),
    radialPushScale_one_right (by norm_num) (by norm_num), one_smul]

/-- At time zero the collar deformation is the identity. -/
private lemma discCollar_zero (v : gaugeDiscBundle ρ) : discCollar hρ (0, v) = v := by
  apply Subtype.ext
  simp [coe_discCollar]

end Collar

/-! ### Attaching a disc bundle -/

section Attach

variable {B : Type w} {F : Type*} {E : B → Type w} {ρ : TotalSpace F E → ℝ}
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {Z : Type w} [TopologicalSpace Z] {X : Set Z}
  {f : gaugeDiscSpherePair ρ ⟶ TopPair.ofSubset (X := TopCat.of Z) X}

/-- *Attaching a disc bundle induces isomorphisms on relative homology.* Let {lean}`ρ` be a fibre
gauge on a real vector bundle $`E \to B`, for instance a fibre norm which is continuous on the total
space, and let $`f : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (Z, X)` be a map of pairs with
{lean}`X` closed in {lean}`Z`. Suppose that {lean}`f` is a closed embedding of $`D_{\rho}(E)` into
{lean}`Z` sending a point into {lean}`X` only if it lies in $`S_{\rho}(E)`, and that {lean}`X`
together with the image of {lean}`f` is all of {lean}`Z`: the space {lean}`Z` is obtained from
{lean}`X` by attaching $`D_{\rho}(E)` along $`S_{\rho}(E)`. Then {lean}`f` induces isomorphisms
$`H_n(D_{\rho}(E), S_{\rho}(E)) \cong H_n(Z, X)` on relative singular homology, with coefficients in
any abelian category with coproducts, in every degree. -/
theorem isIso_singularHomologyMap_of_attach_gaugeDiscBundle
    (hρ : IsFiberGauge ρ) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
    (hf : IsClosedEmbedding (TopPair.Hom.fst f))
    (hfX : ∀ v : gaugeDiscBundle ρ,
      TopPair.Hom.fst f v ∈ X → (v : TotalSpace F E) ∈ gaugeSphereBundle ρ)
    (hfcover : X ∪ range (TopPair.Hom.fst f) = univ) :
    IsIso (TopPair.singularHomologyMap f R n) :=
  TopPair.isIso_singularHomologyMap_of_attach R n f hX hf
    (fun v hv ↦ mem_range_gaugeDiscSpherePair_map.2 (hfX v hv)) hfcover
    (isOpen_outerCollar hρ.continuous) range_gaugeDiscSpherePair_map_subset_outerCollar
    (discCollar hρ) (discCollar_zero hρ) (fun t _ ↦ discCollar_of_mem_range hρ t)
    (fun t _ ↦ discCollar_mem_outerCollar hρ t) (fun _ ↦ discCollar_one_mem_range hρ)

/-- *Attaching a disc bundle induces isomorphisms on relative cohomology.* Under the hypotheses of
{name}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle`, the map of pairs
$`f : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (Z, X)` induces isomorphisms
$`H^n(Z, X) \cong H^n(D_{\rho}(E), S_{\rho}(E))` on relative singular cohomology, with arbitrary
coefficients, in every degree. -/
theorem isIso_singularCohomologyMap_of_attach_gaugeDiscBundle
    (hρ : IsFiberGauge ρ) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
    (k : Type*) [Ring k] [Linear k C] (M : C)
    (hf : IsClosedEmbedding (TopPair.Hom.fst f))
    (hfX : ∀ v : gaugeDiscBundle ρ,
      TopPair.Hom.fst f v ∈ X → (v : TotalSpace F E) ∈ gaugeSphereBundle ρ)
    (hfcover : X ∪ range (TopPair.Hom.fst f) = univ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  TopPair.isIso_singularCohomologyMap_of_attach R k M n f hX hf
    (fun v hv ↦ mem_range_gaugeDiscSpherePair_map.2 (hfX v hv)) hfcover
    (isOpen_outerCollar hρ.continuous) range_gaugeDiscSpherePair_map_subset_outerCollar
    (discCollar hρ) (discCollar_zero hρ) (fun t _ ↦ discCollar_of_mem_range hρ t)
    (fun t _ ↦ discCollar_mem_outerCollar hρ t) (fun _ ↦ discCollar_one_mem_range hρ)

end Attach

/-! ### Attaching several disc bundles -/

section Several

variable {ι : Type w} {B : ι → Type w} {F : ι → Type*} {E : ∀ a, B a → Type w}
  {ρ : ∀ a, TotalSpace (F a) (E a) → ℝ} [∀ a, TopologicalSpace (TotalSpace (F a) (E a))]
  {Z : Type w} [TopologicalSpace Z] {X : Set Z}
  (f : ∀ a, gaugeDiscSpherePair (ρ a) ⟶ TopPair.ofSubset (X := TopCat.of Z) X)

/-- If {lean}`X` and the images of the $`f(a)` cover {lean}`Z`, so do {lean}`X` and the image of the
map out of the disjoint union of the disc-sphere pairs which is $`f(a)` on the summand of $`a`. -/
private lemma union_range_sigmaCofanIsColimit_desc
    (hfcover : X ∪ ⋃ a, range (TopPair.Hom.fst (f a)) = univ) :
    X ∪ range (TopPair.Hom.fst
      (Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f)) =
      univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain hz | hz := (hfcover.symm ▸ mem_univ z : z ∈ X ∪ ⋃ a, range (TopPair.Hom.fst (f a)))
  · exact Or.inl hz
  · obtain ⟨a, v, rfl⟩ := mem_iUnion.1 hz
    exact Or.inr ⟨⟨a, v⟩, TopPair.sigmaCofanIsColimit_desc_fst_apply _ f _⟩

/-- The map out of the disjoint union of the disc-sphere pairs which is $`f(a)` on the summand of
$`a` is a closed embedding when the $`f(a)` are, with pairwise disjoint images. -/
private lemma isClosedEmbedding_fst_sigmaCofanIsColimit_desc [Finite ι]
    (hf : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (f a)))
    (hdisj : Pairwise (Disjoint on fun a ↦ range (TopPair.Hom.fst (f a)))) :
    IsClosedEmbedding (TopPair.Hom.fst (Cofan.IsColimit.desc
      (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f)) := by
  rw [TopPair.sigmaCofanIsColimit_desc_fst]
  exact ContinuousMap.isClosedEmbedding_sigma hf hdisj (locallyFinite_of_finite _)

/-- The map out of the disjoint union of the disc-sphere pairs which is $`f(a)` on the summand of
$`a` sends a point into {lean}`X` only if it lies in the disjoint union of the sphere bundles, when
each $`f(a)` sends a point into {lean}`X` only if it lies in the sphere bundle of $`E_a`. -/
private lemma mem_range_sigma_map_of_fst_sigmaCofanIsColimit_desc_mem
    (hfX : ∀ a, ∀ v : gaugeDiscBundle (ρ a),
      TopPair.Hom.fst (f a) v ∈ X → (v : TotalSpace (F a) (E a)) ∈ gaugeSphereBundle (ρ a))
    (x : Σ a, gaugeDiscBundle (ρ a))
    (hx : TopPair.Hom.fst (Cofan.IsColimit.desc
      (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f) x ∈ X) :
    x ∈ range (TopPair.sigma fun a ↦ gaugeDiscSpherePair (ρ a)).map :=
  (TopPair.mem_range_sigma_map _).2 (mem_range_gaugeDiscSpherePair_map.2
    (hfX _ _ (TopPair.sigmaCofanIsColimit_desc_fst_apply _ f x ▸ hx)))

/-- The vectors of the disjoint union of the disc bundles of gauge greater than $`1/2`. -/
private def sigmaOuterCollar : Set (Σ a, gaugeDiscBundle (ρ a)) :=
  {x | x.2 ∈ outerCollar (ρ x.1)}

private lemma range_sigma_map_subset_sigmaOuterCollar :
    range (TopPair.sigma fun a ↦ gaugeDiscSpherePair (ρ a)).map ⊆ sigmaOuterCollar :=
  fun _ hx ↦
    range_gaugeDiscSpherePair_map_subset_outerCollar ((TopPair.mem_range_sigma_map _).1 hx)

private lemma isOpen_sigmaOuterCollar (hρ : ∀ a, Continuous (ρ a)) :
    IsOpen (sigmaOuterCollar (ρ := ρ)) :=
  isOpen_sigma_iff.2 fun a ↦ isOpen_outerCollar (hρ a)

variable [∀ a, TopologicalSpace (B a)] [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  [∀ a b, AddCommGroup (E a b)] [∀ a b, Module ℝ (E a b)] [∀ a b, TopologicalSpace (E a b)]
  [∀ a, FiberBundle (F a) (E a)] [∀ a, VectorBundle ℝ (F a) (E a)]

/-- The radial push {lean}`TauCeti.radialPush (E := ℝ) 2⁻¹` applied to the gauge in every fibre of
every summand of the disjoint union of the disc bundles: the homotopies {name}`discCollar` of the
summands, followed by their inclusions, glued along the disjoint union. -/
private def sigmaDiscCollar (hρ : ∀ a, IsFiberGauge (ρ a)) :
    C(I × Σ a, gaugeDiscBundle (ρ a), Σ a, gaugeDiscBundle (ρ a)) :=
  (ContinuousMap.Homotopy.sigma fun a ↦
    (ContinuousMap.Homotopy.refl ⟨Sigma.mk a, continuous_sigmaMk⟩).comp
      (ContinuousMap.Homotopy.ofApplyZero (f := .id _) (discCollar (hρ a))
        (discCollar_zero (hρ a)))).toContinuousMap

section

variable (hρ : ∀ a, IsFiberGauge (ρ a))

/-- On the summand of $`a`, the collar deformation of the disjoint union is that of
$`D_{\rho_a}(E_a)`. -/
private lemma sigmaDiscCollar_apply (t : I) (x : Σ a, gaugeDiscBundle (ρ a)) :
    sigmaDiscCollar hρ (t, x) = ⟨x.1, discCollar (hρ x.1) (t, x.2)⟩ := by
  obtain ⟨a, v⟩ := x
  simp only [sigmaDiscCollar, ContinuousMap.Homotopy.coe_toContinuousMap,
    ContinuousMap.Homotopy.sigma_apply, ContinuousMap.Homotopy.comp_apply,
    ContinuousMap.Homotopy.refl_apply, ContinuousMap.coe_mk]
  exact congrArg (Sigma.mk a) (ContinuousMap.Homotopy.ofApplyZero_apply (f := .id _) _ _ _)

private lemma sigmaDiscCollar_zero (x : Σ a, gaugeDiscBundle (ρ a)) :
    sigmaDiscCollar hρ (0, x) = x := by
  rw [sigmaDiscCollar_apply, discCollar_zero]

private lemma sigmaDiscCollar_of_mem_range (t : I) {x : Σ a, gaugeDiscBundle (ρ a)}
    (hx : x ∈ range (TopPair.sigma fun a ↦ gaugeDiscSpherePair (ρ a)).map) :
    sigmaDiscCollar hρ (t, x) = x := by
  rw [sigmaDiscCollar_apply,
    discCollar_of_mem_range (hρ x.1) t ((TopPair.mem_range_sigma_map _).1 hx)]

private lemma sigmaDiscCollar_mem_sigmaOuterCollar (t : I) {x : Σ a, gaugeDiscBundle (ρ a)}
    (hx : x ∈ sigmaOuterCollar) : sigmaDiscCollar hρ (t, x) ∈ sigmaOuterCollar := by
  rw [sigmaDiscCollar_apply]
  exact discCollar_mem_outerCollar (hρ x.1) t hx

private lemma sigmaDiscCollar_one_mem_range {x : Σ a, gaugeDiscBundle (ρ a)}
    (hx : x ∈ sigmaOuterCollar) :
    sigmaDiscCollar hρ (1, x) ∈ range (TopPair.sigma fun a ↦ gaugeDiscSpherePair (ρ a)).map := by
  rw [sigmaDiscCollar_apply]
  exact (TopPair.mem_range_sigma_map _).2 (discCollar_one_mem_range (hρ x.1) hx)

end

variable [Finite ι]

/-- The hypotheses of an attachment of several disc bundles make the attachment of their disjoint
union an attachment along a subspace with a deformation neighbourhood, so that its relative homology
is that of the disjoint union of the disc-sphere pairs. -/
private lemma isIso_singularHomologyMap_sigmaCofanIsColimit_desc
    (hρ : ∀ a, IsFiberGauge (ρ a)) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
    (hf : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (f a)))
    (hfX : ∀ a, ∀ v : gaugeDiscBundle (ρ a),
      TopPair.Hom.fst (f a) v ∈ X → (v : TotalSpace (F a) (E a)) ∈ gaugeSphereBundle (ρ a))
    (hdisj : Pairwise (Disjoint on fun a ↦ range (TopPair.Hom.fst (f a))))
    (hfcover : X ∪ ⋃ a, range (TopPair.Hom.fst (f a)) = univ) :
    IsIso (TopPair.singularHomologyMap
      (Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f)
      R n) :=
  TopPair.isIso_singularHomologyMap_of_attach R n _ hX
    (isClosedEmbedding_fst_sigmaCofanIsColimit_desc f hf hdisj)
    (mem_range_sigma_map_of_fst_sigmaCofanIsColimit_desc_mem f hfX)
    (union_range_sigmaCofanIsColimit_desc f hfcover)
    (isOpen_sigmaOuterCollar fun a ↦ (hρ a).continuous) range_sigma_map_subset_sigmaOuterCollar
    (sigmaDiscCollar hρ) (sigmaDiscCollar_zero hρ) (fun t _ ↦ sigmaDiscCollar_of_mem_range hρ t)
    (fun t _ ↦ sigmaDiscCollar_mem_sigmaOuterCollar hρ t)
    (fun _ ↦ sigmaDiscCollar_one_mem_range hρ)

/-- The cohomology form of {name}`isIso_singularHomologyMap_sigmaCofanIsColimit_desc`. -/
private lemma isIso_singularCohomologyMap_sigmaCofanIsColimit_desc
    (hρ : ∀ a, IsFiberGauge (ρ a)) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (hf : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (f a)))
    (hfX : ∀ a, ∀ v : gaugeDiscBundle (ρ a),
      TopPair.Hom.fst (f a) v ∈ X → (v : TotalSpace (F a) (E a)) ∈ gaugeSphereBundle (ρ a))
    (hdisj : Pairwise (Disjoint on fun a ↦ range (TopPair.Hom.fst (f a))))
    (hfcover : X ∪ ⋃ a, range (TopPair.Hom.fst (f a)) = univ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f)
      n) :=
  TopPair.isIso_singularCohomologyMap_of_attach R k M n _ hX
    (isClosedEmbedding_fst_sigmaCofanIsColimit_desc f hf hdisj)
    (mem_range_sigma_map_of_fst_sigmaCofanIsColimit_desc_mem f hfX)
    (union_range_sigmaCofanIsColimit_desc f hfcover)
    (isOpen_sigmaOuterCollar fun a ↦ (hρ a).continuous) range_sigma_map_subset_sigmaOuterCollar
    (sigmaDiscCollar hρ) (sigmaDiscCollar_zero hρ) (fun t _ ↦ sigmaDiscCollar_of_mem_range hρ t)
    (fun t _ ↦ sigmaDiscCollar_mem_sigmaOuterCollar hρ t)
    (fun _ ↦ sigmaDiscCollar_one_mem_range hρ)

/-- *Attaching several disc bundles: relative homology is the coproduct.* Let $`E_a \to B_a`, for
$`a` in a finite type, be real vector bundles with fibre gauges $`\rho_a`, for instance fibre norms
which are continuous on the total spaces, the bundles having possibly different bases and ranks, and
let $`f(a) : (D_{\rho_a}(E_a), S_{\rho_a}(E_a)) \longrightarrow (Z, X)` be maps of pairs with
{lean}`X` closed in {lean}`Z`. Suppose that each $`f(a)` is a closed embedding of $`D_{\rho_a}(E_a)`
into {lean}`Z` sending a point into {lean}`X` only if it lies in $`S_{\rho_a}(E_a)`, that the images
of the $`f(a)` are pairwise disjoint, and that {lean}`X` together with these images is all of
{lean}`Z`: the space {lean}`Z` is obtained from {lean}`X` by attaching the disc bundles
$`D_{\rho_a}(E_a)` along their sphere bundles. Then, in every degree and with coefficients in any
abelian category with coproducts, $`H_n(Z, X)` is the coproduct of the
$`H_n(D_{\rho_a}(E_a), S_{\rho_a}(E_a))`, with the maps induced by the $`f(a)` as the coproduct
inclusions. -/
def isColimitCofanSingularHomologyOfAttachGaugeDiscBundle
    (hρ : ∀ a, IsFiberGauge (ρ a)) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
    (hf : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (f a)))
    (hfX : ∀ a, ∀ v : gaugeDiscBundle (ρ a),
      TopPair.Hom.fst (f a) v ∈ X → (v : TotalSpace (F a) (E a)) ∈ gaugeSphereBundle (ρ a))
    (hdisj : Pairwise (Disjoint on fun a ↦ range (TopPair.Hom.fst (f a))))
    (hfcover : X ∪ ⋃ a, range (TopPair.Hom.fst (f a)) = univ) :
    IsColimit (Cofan.mk ((TopPair.ofSubset (X := TopCat.of Z) X).singularHomology R n)
      fun a ↦ TopPair.singularHomologyMap (f a) R n) :=
  have := isIso_singularHomologyMap_sigmaCofanIsColimit_desc f hρ hX R n hf hfX hdisj hfcover
  -- Finite coproducts are exact in an abelian category, which has finite biproducts.
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  IsColimit.ofIsoColimit
    (TopPair.isColimitCofanSingularHomology (fun a ↦ gaugeDiscSpherePair (ρ a)) C R n)
    (Cofan.ext (asIso (TopPair.singularHomologyMap (Cofan.IsColimit.desc
      (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f) R n)) fun a ↦ by
      rw [cofan_mk_inj, cofan_mk_inj, asIso_hom, ← TopPair.singularHomologyMap_comp]
      exact congrArg (TopPair.singularHomologyMap · R n) (Cofan.IsColimit.fac _ f a))

/-- *Attaching several disc bundles: relative cohomology is the product.* Under the hypotheses of
{name}`TauCeti.isColimitCofanSingularHomologyOfAttachGaugeDiscBundle`, in every degree and with
arbitrary coefficients, $`H^n(Z, X)` is the product of the $`H^n(D_{\rho_a}(E_a), S_{\rho_a}(E_a))`,
with the maps induced by the $`f(a)` as the product projections. -/
def isLimitFanSingularCohomologyOfAttachGaugeDiscBundle
    (hρ : ∀ a, IsFiberGauge (ρ a)) (hX : IsClosed X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (hf : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (f a)))
    (hfX : ∀ a, ∀ v : gaugeDiscBundle (ρ a),
      TopPair.Hom.fst (f a) v ∈ X → (v : TotalSpace (F a) (E a)) ∈ gaugeSphereBundle (ρ a))
    (hdisj : Pairwise (Disjoint on fun a ↦ range (TopPair.Hom.fst (f a))))
    (hfcover : X ∪ ⋃ a, range (TopPair.Hom.fst (f a)) = univ) :
    IsLimit (Fan.mk ((TopPair.ofSubset (X := TopCat.of Z) X).singularCohomology R k M n)
      fun a ↦ TopPair.singularCohomologyMap (f a) n) := by
  have := isIso_singularCohomologyMap_sigmaCofanIsColimit_desc f hρ hX R k M n hf hfX hdisj
    hfcover
  refine IsLimit.ofIsoLimit
    (TopPair.isLimitFanSingularCohomology (fun a ↦ gaugeDiscSpherePair (ρ a)) C R k M n)
    (Fan.ext (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (Cofan.IsColimit.desc
      (TopPair.sigmaCofanIsColimit fun a ↦ gaugeDiscSpherePair (ρ a)) f) n)).symm fun a ↦ ?_)
  rw [fan_mk_proj, fan_mk_proj, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
    ← TopPair.singularCohomologyMap_comp]
  exact congrArg (TopPair.singularCohomologyMap · n) (Cofan.IsColimit.fac _ f a)

end Several

end TauCeti
