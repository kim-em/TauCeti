/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.Sheaves.Cech.DisjointUnion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic sections over a disjoint union of complex manifolds

Let $`V` be a vector bundle over the disjoint union $`\Sigma i, X i` of complex manifolds on a
common model, such as the normalization of a nodal curve, whose components are the $`X i`. On the
component $`X i`, $`V` restricts to its pullback $`\iota_i^* V` along the inclusion $`\iota_i` given
by {name}`Sigma.mk` $`i` ({name}`ContinuousMap.sigmaMk` $`i`), whose fibre at $`x` is the fibre of
$`V` at $`\langle i, x\rangle`.

The inclusion $`\iota_i` is an open embedding, and the charts of the disjoint union are those of its
components, so a section of $`V` over the image $`\iota_i(W)` of an open set $`W \subseteq X i` is
holomorphic exactly when its pullback along $`\iota_i`, a section of $`\iota_i^* V` over $`W`, is.
Restriction of the sheaf of holomorphic sections of $`V` to $`X i` is therefore the sheaf of
holomorphic sections of $`\iota_i^* V`
({forward}`TauCeti.holomorphicSectionSheaf.sigmaRestrictIso`). Two consequences turn statements
about the components into statements about the disjoint union.

* If every $`\iota_i^* V` has vanishing first Čech cohomology, so does $`V`
  ({forward}`TauCeti.isZero_holomorphicSectionCechCohomology_one_sigma`), by the vanishing of degree
  one Čech cohomology of a disjoint union of open pieces
  ({name}`TauCeti.Topology.isZero_cechCohomology_one_sigma`).
* Every global holomorphic section of $`\iota_i^* V` is the pullback of a global holomorphic section
  of $`V`, equal to it on the copy of $`X i` and to $`0` on the other components, which do not meet
  it ({forward}`TauCeti.holomorphicSectionSheaf.exists_forall_apply_mk_eq`). So if the global
  holomorphic sections of $`\iota_i^* V` take every value at $`x`, the global holomorphic sections
  of $`V` take every value at $`\langle i, x\rangle`
  ({forward}`TauCeti.holomorphicSectionSheaf.sectionEval_surjective_sigma`).

For a map $`u` from the normalization of a nodal curve of genus $`0` to a complex manifold $`M`, and
$`V = u^* TM`, these are the inputs, on the normalization, of the normalization sequence of
$`u^* TM` on the nodal curve: $`H^1 = 0` and global generation on each component give $`H^1 = 0` on
the normalization and the surjectivity of the node differences on global sections.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, proof of Lemma 10.
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, §12 and §29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] (V : (Σ i, X i) → Type)

namespace holomorphicSectionSheaf

/-- The image $`\iota_i(W)` of an open set {lean}`W` of the component {lean}`X i` in the disjoint
union. -/
private abbrev image (i : ι) (W : Opens (X i)) : Opens (Σ i, X i) :=
  (IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
    IsOpenEmbedding.sigmaMk).obj W

/-- The point of the image $`\iota_i(W)` over a point {lean}`x` of {lean}`W`. -/
private def imageMk (i : ι) (W : Opens (X i)) (x : W) : image i W :=
  ⟨⟨i, x⟩, x, x.property, rfl⟩

/-- The value at {lean}`x` of the pullback along $`\iota_i` of a section {lean}`s` of {lean}`V` over
$`\iota_i(W)`, a vector of the fibre of $`\iota_i^* V` at {lean}`x`. -/
private def restrictValue {i : ι} {W : Opens (X i)} (s : (y : image i W) → V y) (x : W) :
    ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) x :=
  s (imageMk i W x)

/-- The value of a section {lean}`t` of $`\iota_i^* V` over {lean}`W` at a point {lean}`y` of the
image $`\iota_i(W)`, which lies over {lean}`y.2` in the component {lean}`y.1 = i`. -/
private def imageValue {i : ι} {W : Opens (X i)}
    (t : (x : W) → ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) x) :
    ∀ (y : Σ i, X i) (h : y.1 = i), cast (congrArg X h) y.2 ∈ W → V y
  | ⟨_, x⟩, rfl, hx => t ⟨x, hx⟩

private theorem exists_eq_and_mem {i : ι} {W : Opens (X i)} {y : Σ i, X i} (hy : y ∈ image i W) :
    ∃ h : y.1 = i, cast (congrArg X h) y.2 ∈ W := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨rfl, hx⟩

/-- The section of {lean}`V` over the image $`\iota_i(W)` whose pullback along $`\iota_i` is
{lean}`t`. -/
private def imageSection {i : ι} {W : Opens (X i)}
    (t : (x : W) → ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) x) (y : image i W) : V y :=
  imageValue V t y (exists_eq_and_mem y.property).1 (exists_eq_and_mem y.property).2

private theorem restrictValue_imageSection {i : ι} {W : Opens (X i)}
    (t : (x : W) → ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) x) :
    restrictValue V (imageSection V t) = t :=
  rfl

private theorem imageSection_restrictValue {i : ι} {W : Opens (X i)} (s : (y : image i W) → V y) :
    imageSection V (restrictValue V s) = s := by
  funext ⟨_, x, hx, rfl⟩
  rfl

end holomorphicSectionSheaf

variable [∀ i, ChartedSpace H (X i)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, AddCommGroup (V x)]

variable [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

namespace holomorphicSectionSheaf

/-- The pullback along $`\iota_i` of a holomorphic section of {lean}`V` over $`\iota_i(W)` is a
holomorphic section of $`\iota_i^* V` over {lean}`W`. -/
private theorem contMDiff_restrictValue {i : ι} {W : Opens (X i)}
    (s : (holomorphicSectionSheaf I F V).obj.obj (op (image i W))) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : W ↦ TotalSpace.mk' F
      (E := (ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) (x : X i) (restrictValue V s x)) := by
  intro x
  refine (contMDiffAt_mk_subtype_iff (V := (ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) _
    (fun z ↦ extendSectionByZero s ⟨i, z⟩)
    (fun z ↦ extendSectionByZero_apply_coe s (imageMk i W z)) x).2 ?_
  refine ((isLocalDiffeomorph_sigmaMk (I := I) (n := ω) i (x : X i))
    |>.contMDiffAt_section_iff_pullback (f := ContinuousMap.sigmaMk i) le_rfl).1 ?_
  exact (contMDiffAt_mk_subtype_iff_extendSectionByZero s (imageMk i W x)).1 (contMDiff s _)

/-- A section of {lean}`V` over $`\iota_i(W)` whose pullback along $`\iota_i` is holomorphic is
holomorphic. -/
private theorem contMDiff_imageSection {i : ι} {W : Opens (X i)}
    (t : (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj.obj
      (op W)) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω
      (fun y : image i W ↦ TotalSpace.mk' F (y : Σ i, X i) (imageSection V t y)) := by
  -- the extensions by zero of `t` to the component and of its image to the disjoint union agree
  have hext (z : X i) :
      extendSectionByZero (imageSection V t) ⟨i, z⟩ = extendSectionByZero t z := by
    by_cases hz : z ∈ W
    · exact (extendSectionByZero_apply_coe _ (imageMk i W ⟨z, hz⟩)).trans
        (extendSectionByZero_apply_coe t ⟨z, hz⟩).symm
    · have : (⟨i, z⟩ : Σ i, X i) ∉ image i W := by
        rintro ⟨z', hz', h⟩
        obtain rfl := sigma_mk_injective h
        exact hz hz'
      rw [extendSectionByZero_of_notMem _ this, extendSectionByZero_of_notMem t hz]
      -- the two zeros are the zero of `V ⟨i, z⟩`, the second seen as the fibre of `ι_i* V` at `z`
      rfl
  rintro ⟨_, x, hx, rfl⟩
  refine (contMDiffAt_mk_subtype_iff_extendSectionByZero _ _).2 ?_
  refine ((isLocalDiffeomorph_sigmaMk (I := I) (n := ω) i x).contMDiffAt_section_iff_pullback
    (f := ContinuousMap.sigmaMk i) le_rfl).2 ?_
  -- `ContinuousMap.sigmaMk i z` is `⟨i, z⟩` by definition
  simp only [show ∀ z, extendSectionByZero (imageSection V t) (ContinuousMap.sigmaMk i z) =
    extendSectionByZero t z from hext]
  exact (contMDiffAt_mk_subtype_iff_extendSectionByZero t ⟨x, hx⟩).1 (contMDiff t _)

/-- The pullback along $`\iota_i` of holomorphic sections of {lean}`V` over $`\iota_i(W)`, as a
linear equivalence with the holomorphic sections of $`\iota_i^* V` over {lean}`W`. -/
private def sigmaRestrictEquiv (i : ι) (W : Opens (X i)) :
    (holomorphicSectionSheaf I F V).obj.obj (op (image i W)) ≃ₗ[ℂ]
      (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj.obj
        (op W) where
  toFun s := ofContMDiff (restrictValue V s) (contMDiff_restrictValue I F V s)
  invFun t := ofContMDiff (imageSection V t) (contMDiff_imageSection I F V t)
  map_add' _ _ := ext fun _ ↦ by
    simp only [ofContMDiff_apply, add_apply, restrictValue]
    -- the addition of the fibre of `ι_i* V` at `x` is that of `V ⟨i, x⟩` by definition
    rfl
  map_smul' _ _ := ext fun _ ↦ by
    simp only [ofContMDiff_apply, smul_apply, restrictValue, RingHom.id_apply]
    -- the scalar action on the fibre of `ι_i* V` at `x` is that on `V ⟨i, x⟩` by definition
    rfl
  left_inv s := ext fun y ↦ by
    simp only [ofContMDiff_apply, coe_ofContMDiff, imageSection_restrictValue]
  right_inv t := ext fun x ↦ by
    simp only [ofContMDiff_apply, coe_ofContMDiff, restrictValue_imageSection]

private theorem sigmaRestrictEquiv_apply (i : ι) (W : Opens (X i))
    (s : (holomorphicSectionSheaf I F V).obj.obj (op (image i W))) (x : W) :
    sigmaRestrictEquiv I F V i W s x = s (imageMk i W x) :=
  ofContMDiff_apply _ _ x

private theorem sigmaRestrictEquiv_symm_apply (i : ι) (W : Opens (X i))
    (t : (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj.obj
      (op W)) (x : W) :
    (sigmaRestrictEquiv I F V i W).symm t (imageMk i W x) = t x :=
  ofContMDiff_apply _ _ _

/-- *Restriction to a component.* The restriction of the sheaf of holomorphic sections of a vector
bundle {lean}`V` on a disjoint union {lean}`Σ i, X i` to the component {lean}`X i`, along the open
embedding $`\iota_i` given by {name}`Sigma.mk` $`i`, is the sheaf of holomorphic sections of the
pullback $`\iota_i^* V`: a section over $`\iota_i(W)` corresponds to its pullback along $`\iota_i`.
-/
def sigmaRestrictIso (i : ι) :
    (IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
      IsOpenEmbedding.sigmaMk).op ⋙
        (holomorphicSectionSheaf I F V).obj ≅
      (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj :=
  NatIso.ofComponents (fun W ↦ (sigmaRestrictEquiv I F V i W.unop).toModuleIso) fun h ↦
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ ext fun x ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, Functor.comp_map, map_apply]
      exact (sigmaRestrictEquiv_apply I F V i _ _ x).trans <| (map_apply _ s _).trans
        (sigmaRestrictEquiv_apply I F V i _ s (Opens.inclusion (leOfHom h.unop) x)).symm

/-- The section of $`\iota_i^* V` corresponding to a section {lean}`s` of {lean}`V` over
$`\iota_i(W)` takes at {lean}`x` the value of {lean}`s` at $`\langle i, x\rangle`. -/
theorem sigmaRestrictIso_hom_app_apply (i : ι) (W : (Opens (X i))ᵒᵖ)
    (s : (holomorphicSectionSheaf I F V).obj.obj
      (op ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj W.unop)))
    (x : W.unop) :
    (sigmaRestrictIso I F V i).hom.app W s x = s ⟨⟨i, x⟩, x, x.property, rfl⟩ := by
  simp only [sigmaRestrictIso, NatIso.ofComponents_hom_app, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  exact sigmaRestrictEquiv_apply I F V i W.unop s x

/-- The section of {lean}`V` over $`\iota_i(W)` corresponding to a section {lean}`t` of
$`\iota_i^* V` over {lean}`W` takes at $`\langle i, x\rangle` the value of {lean}`t` at {lean}`x`.
-/
theorem sigmaRestrictIso_inv_app_apply (i : ι) (W : (Opens (X i))ᵒᵖ)
    (t : (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj.obj W)
    (x : W.unop) :
    toFun I F V (U := op ((IsOpenEmbedding.functor
      (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
      IsOpenEmbedding.sigmaMk).obj W.unop))
      ((sigmaRestrictIso I F V i).inv.app W t) ⟨⟨i, x⟩, x, x.property, rfl⟩ = t x := by
  simp only [sigmaRestrictIso, NatIso.ofComponents_inv_app, LinearEquiv.toModuleIso_inv,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  exact sigmaRestrictEquiv_symm_apply I F V i W.unop t x

/-- *Extension by zero from a component.* Every global holomorphic section {lean}`t` of the pullback
$`\iota_i^* V` of {lean}`V` to the component {lean}`X i` is the pullback of a global holomorphic
section of {lean}`V`: the section equal to {lean}`t` on the copy of {lean}`X i` and to $`0` on the
other components, which do not meet it. -/
theorem exists_forall_apply_mk_eq {i : ι}
    (t : (holomorphicSectionSheaf I F ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V)).obj.obj
      (op ⊤)) :
    ∃ σ : (holomorphicSectionSheaf I F V).obj.obj (op ⊤),
      ∀ x : X i, σ ⟨⟨i, x⟩, trivial⟩ = t ⟨x, trivial⟩ := by
  classical
  -- the copy `A` of `X i` and its complement, both open
  let A : Opens (Σ i, X i) := (IsOpenEmbedding.functor
    (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩) IsOpenEmbedding.sigmaMk).obj ⊤
  have hA : IsClopen (A : Set (Σ i, X i)) := by
    convert isClopen_range_sigmaMk (X := X) (i := i) using 1
    exact Set.image_univ
  let U : Bool → Opens (Σ i, X i)
    | true => A
    | false => ⟨(A : Set (Σ i, X i))ᶜ, hA.isClosed.isOpen_compl⟩
  let s : ∀ b, (holomorphicSectionSheaf I F V).obj.obj (op (U b))
    | true => (sigmaRestrictIso I F V i).inv.app (op ⊤) t
    | false => 0
  have hs : ∀ b b' (y : Σ i, X i) (hb : y ∈ U b) (hb' : y ∈ U b'),
      s b ⟨y, hb⟩ = s b' ⟨y, hb'⟩ := by
    rintro (_ | _) (_ | _) y hb hb'
    exacts [rfl, (hb hb').elim, (hb' hb).elim, rfl]
  obtain ⟨σ, hσ⟩ := exists_gluing_of_le U s hs (W := ⊤) fun y _ ↦ by
    by_cases hy : y ∈ A
    exacts [Opens.mem_iSup.2 ⟨true, hy⟩, Opens.mem_iSup.2 ⟨false, hy⟩]
  exact ⟨σ, fun x ↦ (hσ true ⟨i, x⟩ trivial ⟨x, trivial, rfl⟩).trans
    (sigmaRestrictIso_inv_app_apply I F V i (op ⊤) t ⟨x, trivial⟩)⟩

/-- *Global generation on a disjoint union.* If the global holomorphic sections of the pullback
$`\iota_i^* V` of {lean}`V` to the component $`X i` of a point $`p = \langle i, x\rangle` take every
value at $`x`, then the global holomorphic sections of {lean}`V` take every value at {lean}`p`. -/
theorem sectionEval_surjective_sigma {p : Σ i, X i}
    (h : Function.Surjective (sectionEval I F
      ((ContinuousMap.sigmaMk p.fst : X p.fst → Σ i, X i) *ᵖ V) ⊤ p.snd trivial)) :
    Function.Surjective (sectionEval I F V ⊤ p trivial) := by
  intro v
  obtain ⟨t, rfl⟩ := h v
  obtain ⟨σ, hσ⟩ := exists_forall_apply_mk_eq I F V t
  exact ⟨σ, (sectionEval_apply _ _ _ σ).trans <| (hσ p.snd).trans (sectionEval_apply _ _ _ t).symm⟩

end holomorphicSectionSheaf

/-- *$`H^1` on a disjoint union.* If the pullback $`\iota_i^* V` of a vector bundle {lean}`V` on
{lean}`Σ i, X i` to each component $`X i` has vanishing first Čech cohomology of holomorphic
sections, so does {lean}`V`. -/
theorem isZero_holomorphicSectionCechCohomology_one_sigma
    (h : ∀ i, IsZero (holomorphicSectionCechCohomology I F
      ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) 1)) :
    IsZero (holomorphicSectionCechCohomology I F V 1) :=
  Topology.isZero_cechCohomology_one_sigma (holomorphicSectionSheaf I F V) fun i ↦
    (h i).of_iso ((Topology.cechCohomology (TopCat.of (X i)) (ModuleCat.{0} ℂ) 1).mapIso
      (holomorphicSectionSheaf.sigmaRestrictIso I F V i))

end TauCeti
