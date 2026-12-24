/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Geometry.Symplectic.Manifold.SectionZeroCharge
import scripts.DocRoles

set_option doc.verso true

/-!
# Charges of discs from a relative cohomology class

Let $`Z` be a subset of a space $`Y`. Taubes's reconstruction of pseudoholomorphic curves takes as
input an integer for every disc $`\sigma : \mathbb{D} \to Y` whose preimage $`\sigma^{-1}(Z)` is
compact, subject to the laws of a positive cohomology assignment
({name}`TauCeti.PositiveCohomologyAssignment`). This file produces such integers from any relative
class $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})`.

*The relative class of a disc.* The disc $`\mathbb{D}` carries the orientation of $`\mathbb{C}`, and
its fundamental class $`[\mathbb{D}]_A \in H_2(\mathbb{D}, \mathbb{D} \setminus A; \mathbb{Z})`
along the compact set $`A = \sigma^{-1}(Z)`
({name}`TauCeti.HomologicalOrientation.fundamentalClassOn`) is pushed forward by the map of pairs
$`\sigma : (\mathbb{D}, \mathbb{D} \setminus A) \longrightarrow (Y, Y \setminus Z)` to the class

$`\sigma_*[\mathbb{D}]_A \in H_2(Y, Y \setminus Z; \mathbb{Z})`

({forward}`ContinuousMap.relativeDiscClass`). It obeys, as an identity of homology classes, all the
laws of a positive cohomology assignment other than positivity:

* *vacuum*: it vanishes when $`\sigma` misses $`Z`
  ({forward}`ContinuousMap.relativeDiscClass_eq_zero`), since it then factors through
  $`H_2(\mathbb{D}, \mathbb{D}) = 0`;
* *homotopy*: it is constant along a homotopy whose total preimage of $`Z` is compact
  ({forward}`ContinuousMap.relativeDiscClass_eq_of_homotopy`): the homotopy is a homotopy of maps of
  pairs $`(\mathbb{D}, \mathbb{D} \setminus S) \longrightarrow (Y, Y \setminus Z)`, for $`S` the
  projection of that preimage to $`\mathbb{D}`;
* *degree*: it multiplies by the degree of a proper reparametrization
  $`\theta : \mathbb{D} \to \mathbb{D}` ({forward}`ContinuousMap.relativeDiscClass_comp`), because
  $`\theta_*[\mathbb{D}]_{\theta^{-1}(A)} = \deg \theta \cdot [\mathbb{D}]_A`
  ({name}`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage`);
* *additivity*: it is the sum of the classes of finitely many disjoint subdiscs containing
  $`\sigma^{-1}(Z)`, parametrized by orientation-preserving open embeddings
  $`\mathbb{D} \to \mathbb{D}`
  ({forward}`ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding`), in particular of round
  subdiscs ({forward}`ContinuousMap.relativeDiscClass_eq_sum`), because the fundamental class along
  $`A` splits along them ({name}`TauCeti.HomologicalOrientation`:
  {name (full := TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding)}`fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding`).

*The charge of a relative class.* Pairing with a class $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})`
turns these laws into the laws of an integer assignment: the *charge*
$`\operatorname{relativeCharge}(c, \sigma)` is the Kronecker pairing
$`\langle c, \sigma_*[\mathbb{D}]_A \rangle = \langle \sigma^* c, [\mathbb{D}]_A \rangle`, the
relative Euler degree of $`c` along $`\sigma`. It is additive in $`c`
({forward}`TauCeti.relativeCharge_add`, {forward}`TauCeti.relativeCharge_zsmul`,
{forward}`TauCeti.relativeCharge_sum`) and obeys the vacuum, homotopy, degree and additivity laws
for every $`c` ({forward}`TauCeti.relativeCharge_eq_zero`,
{forward}`TauCeti.relativeCharge_eq_of_homotopy`, {forward}`TauCeti.relativeCharge_comp`,
{forward}`TauCeti.relativeCharge_eq_sum`). When it is positive on the nonconstant pseudoholomorphic
discs meeting $`Z`, the charges form a positive cohomology assignment
({forward}`TauCeti.PositiveCohomologyAssignment.ofRelativeClass`).

*Changing the set.* For $`Z \subseteq Z'`, the relative class along $`Z'` restricts to the one along
$`Z` ({forward}`ContinuousMap.localHomologyRestriction_relativeDiscClass`), so a class over $`Z` and
its image over $`Z'` give the same charges
({forward}`TauCeti.relativeCharge_singularCohomologyMap_ofSubsetMap`). Hence the sum of the
assignments of classes over closed sets $`\mathit{Zs}(i)` is given by the sum of their images over
$`\bigcup_i \mathit{Zs}(i)`
({forward}`TauCeti.PositiveCohomologyAssignment.charge_sum_ofRelativeClass`).

*Sections of line bundles.* For a continuous map $`\alpha` to the total space of a complex line
bundle, such as a section, with zero set $`Z`, the zero charges of discs
({name}`ContinuousMap.sectionZeroCharge`) are the charges of the relative Euler class
$`\alpha^* U \in H^2(Y, Y \setminus Z; \mathbb{Z})`, the pull-back of the Thom class $`U` of the
bundle ({forward}`ContinuousMap.sectionZeroCharge_eq_relativeCharge`). So the framed charges of a
Hermitian line with a framing section are the relative Euler degrees of one class on $`Y`, read
along each disc.

## Main definitions

* $`\operatorname{relativeDiscClass}(\sigma, Z, h)`: the class
  $`\sigma_*[\mathbb{D}]_{\sigma^{-1}(Z)} \in H_2(Y, Y \setminus Z; \mathbb{Z})`.
* $`\operatorname{relativeCharge}(c, \sigma, h)`: the Kronecker pairing of
  $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})` with it.
* {forward}`TauCeti.PositiveCohomologyAssignment.ofRelativeClass`: the positive cohomology
  assignment of a relative class whose charges are positive on pseudoholomorphic discs.

## Main results

* {forward}`ContinuousMap.relativeDiscClass_eq_zero`,
  {forward}`ContinuousMap.relativeDiscClass_eq_of_homotopy`,
  {forward}`ContinuousMap.relativeDiscClass_comp`,
  {forward}`ContinuousMap.relativeDiscClass_eq_sum`: the vacuum, homotopy, degree and additivity
  laws of the relative class of a disc.
* {forward}`TauCeti.relativeCharge_eq_zero`, {forward}`TauCeti.relativeCharge_eq_of_homotopy`,
  {forward}`TauCeti.relativeCharge_comp`, {forward}`TauCeti.relativeCharge_eq_sum`: the same laws
  for the charge of any relative class.
* {forward}`TauCeti.relativeCharge_singularCohomologyMap_ofSubsetMap`,
  {forward}`TauCeti.PositiveCohomologyAssignment.charge_sum_ofRelativeClass`: charges are unchanged
  by enlarging the set, and sums of assignments of relative classes are charges of one class.
* {forward}`TauCeti.relativeCharge_coe_eq_singularKronecker_localOrientation`: the charge of the
  unit disc $`\mathbb{D} \hookrightarrow \mathbb{C}` for a class of
  $`(\mathbb{C}, \mathbb{C} \setminus \{0\})` is its pairing with the local orientation of
  $`\mathbb{C}`.
* {forward}`ContinuousMap.sectionZeroCharge_eq_relativeCharge`: the zero charge of a disc for a map
  to a complex line bundle is the charge of the pulled-back Thom class, and
  {forward}`ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero` reads it along any set
  containing the zeros.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (fundamental classes along compact sets).
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set Topology TauCeti
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc Manifold ContDiff

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]

/-! ### The relative class of a disc -/

/-- The *relative class of a disc* $`\sigma : \mathbb{D} \to Y` along a set $`Z \subseteq Y` with
compact preimage $`A = \sigma^{-1}(Z)`: the image
$`\sigma_*[\mathbb{D}]_A \in H_2(Y, Y \setminus Z; \mathbb{Z})` of the fundamental class of
$`\mathbb{D}` along $`A`, for the orientation of $`\mathbb{C}`, under the map of pairs
$`\sigma : (\mathbb{D}, \mathbb{D} \setminus A) \longrightarrow (Y, Y \setminus Z)`. -/
def relativeDiscClass (σ : C(𝔻, Y)) (Z : Set Y) (h : IsCompact (σ ⁻¹' Z)) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) Z 2 :=
  localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl _) 2
    (((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn Complex.finrank_real_complex h)

/-- The relative class of a disc is the image of the fundamental class of $`\mathbb{D}` along
$`\sigma^{-1}(Z)` under the map of local homology induced by {lean}`σ`. -/
theorem relativeDiscClass_def (σ : C(𝔻, Y)) (Z : Set Y) (h : IsCompact (σ ⁻¹' Z)) :
    σ.relativeDiscClass Z h =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl _) 2
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h) :=
  (rfl)

/-- *The vacuum law.* A disc missing {lean}`Z` has relative class zero. -/
theorem relativeDiscClass_eq_zero {σ : C(𝔻, Y)} {Z : Set Y} (h : IsCompact (σ ⁻¹' Z))
    (hZ : ∀ z, σ z ∉ Z) : σ.relativeDiscClass Z h = 0 := by
  -- The map of pairs factors through `H₂(𝔻, 𝔻) = 0`, the local homology along `∅`.
  have hmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl (σ ⁻¹' Z)) 2 = 0 := by
    rw [← localHomologyRestriction_comp_localHomologyMap _ σ (empty_subset _)
        fun z hz ↦ (hZ z hz).elim,
      (isZero_localHomology_empty _ 2).eq_zero_of_tgt (localHomologyRestriction _ _ 2),
      Limits.zero_comp]
  rw [relativeDiscClass, hmap]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- *The homotopy law.* Discs joined by a homotopy whose total preimage of {lean}`Z` is compact have
the same relative class. -/
theorem relativeDiscClass_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁) {Z : Set Y}
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : σ₀.relativeDiscClass Z h₀ = σ₁.relativeDiscClass Z h₁ := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  -- The projection `S ⊆ 𝔻` of the total preimage of `Z` contains both preimages.
  set S := Prod.snd '' ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)
  have hS : IsCompact S := hF.image continuous_snd
  have hS₀ : σ₀ ⁻¹' Z ⊆ S := fun z hz ↦ ⟨(0, z), by simpa using hz, rfl⟩
  have hS₁ : σ₁ ⁻¹' Z ⊆ S := fun z hz ↦ ⟨(1, z), by simpa using hz, rfl⟩
  rw [relativeDiscClass, relativeDiscClass,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ hS h₀ hS₀,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ hS h₁ hS₁,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_comp_localHomologyMap, localHomologyRestriction_comp_localHomologyMap,
    localHomologyMap_eq_of_homotopy _ F fun τ y hy hFy ↦
      hy (mem_image_of_mem Prod.snd (show (τ, y) ∈ (F : unitInterval × 𝔻 → Y) ⁻¹' Z from hFy))]

/-- *The degree law.* For a proper reparametrization $`\theta : \mathbb{D} \to \mathbb{D}`, the
relative class of $`\sigma \circ \theta` is $`\deg \theta` times that of {lean}`σ`, the degree being
taken for any orientation {lean}`o` of $`\mathbb{D}` on both sides. -/
theorem relativeDiscClass_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)} {Z : Set Y}
    (h : IsCompact (σ ⁻¹' Z)) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ)
    (h' : IsCompact ((σ.comp θ) ⁻¹' Z)) :
    (σ.comp θ).relativeDiscClass Z h' =
      o.degree o Complex.finrank_real_complex θ • σ.relativeDiscClass Z h := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [O.degree_self_eq Complex.finrank_real_complex o, relativeDiscClass, relativeDiscClass,
    ← map_zsmul,
    ← O.localHomologyMap_fundamentalClassOn_preimage O _ Complex.finrank_real_complex hθ h,
    ← ConcreteCategory.comp_apply, localHomologyMap_comp]

/-- *Additivity over embedded subdiscs.* Let $`e i : \mathbb{D} \to \mathbb{D}` be finitely many
open embeddings that preserve the orientation, in the sense that $`e(i)` read in $`\mathbb{C}` pulls
the canonical orientation of $`\mathbb{C}` back to its restriction to $`\mathbb{D}`, with pairwise
disjoint images containing $`\sigma^{-1}(Z)`. Then the relative class of {lean}`σ` is the sum of the
relative classes of its restrictions $`\sigma \circ e i`. The family may be empty. -/
theorem relativeDiscClass_eq_sum_of_isOpenEmbedding {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    {Z : Set Y} (h : IsCompact (σ ⁻¹' Z)) (e : ι → C(𝔻, 𝔻)) (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, z ∈ range (e i)) (h' : ∀ i, IsCompact ((σ.comp (e i)) ⁻¹' Z)) :
    σ.relativeDiscClass Z h = ∑ i, (σ.comp (e i)).relativeDiscClass Z (h' i) := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [relativeDiscClass, O.fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding _ h he
    (fun i k hik ↦ (hdisj hik).mono inter_subset_right inter_subset_right)
    (fun z hz ↦ mem_iUnion.2 (hcov z hz)), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Each `e i` pulls the orientation of `𝔻` back to itself.
  have hO : O.comap (he i) = O := by rw [HomologicalOrientation.comap_comap]; exact ho i
  rw [hO, relativeDiscClass, ← ConcreteCategory.comp_apply, localHomologyMap_comp]

/-- *Additivity.* If finitely many disjoint round discs $`B(c_i, r_i) \subseteq \mathbb{D}` contain
$`\sigma^{-1}(Z)`, the relative class of {lean}`σ` is the sum of the relative classes of its
restrictions $`\sigma \circ s_i` to them, where $`s_i` is {name}`TauCeti.Complex.UnitDisc.subdisc`
applied to $`c_i` and $`r_i`. The family may be empty. -/
theorem relativeDiscClass_eq_sum {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)} {Z : Set Y}
    (h : IsCompact (σ ⁻¹' Z)) (c : ι → ℂ) (r : ι → ℝ) (hc : ∀ i, ‖c i‖ + r i ≤ 1)
    (hr : ∀ i, 0 < r i) (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (c i) (r i))
    (h' : ∀ i, IsCompact ((σ.comp (subdisc (c i) (r i) (hc i) (hr i))) ⁻¹' Z)) :
    σ.relativeDiscClass Z h =
      ∑ i, (σ.comp (subdisc (c i) (r i) (hc i) (hr i))).relativeDiscClass Z (h' i) :=
  relativeDiscClass_eq_sum_of_isOpenEmbedding h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij))
    (fun z hz ↦ (hcov z hz).imp fun _ ↦ mem_range_subdisc.2) h'

/-- *Restriction to a smaller set.* For $`Z \subseteq Z'`, the relative class of {lean}`σ` along
{lean}`Z'` restricts under
$`H_2(Y, Y \setminus Z'; \mathbb{Z}) \longrightarrow H_2(Y, Y \setminus Z; \mathbb{Z})` to its
relative class along {lean}`Z`. -/
theorem localHomologyRestriction_relativeDiscClass {σ : C(𝔻, Y)} {Z Z' : Set Y} (hZ : Z ⊆ Z')
    (h : IsCompact (σ ⁻¹' Z)) (h' : IsCompact (σ ⁻¹' Z')) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hZ 2 (σ.relativeDiscClass Z' h') =
      σ.relativeDiscClass Z h := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [relativeDiscClass, relativeDiscClass, ← ConcreteCategory.comp_apply,
    localHomologyMap_comp_localHomologyRestriction,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ h' h (preimage_mono hZ),
    ← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyMap]

end ContinuousMap

namespace TauCeti

variable {Y : Type} [TopologicalSpace Y] {Z : Set Y}

/-! ### The charge of a relative class -/

/-- The *charge* of a disc $`\sigma : \mathbb{D} \to Y` with compact preimage $`A = \sigma^{-1}(Z)`
for a relative class $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})`: the Kronecker pairing
$`\langle c, \sigma_*[\mathbb{D}]_A \rangle` of {lean}`c` with the relative class of the disc
({name}`ContinuousMap.relativeDiscClass`), equivalently of $`\sigma^* c` with $`[\mathbb{D}]_A`. -/
def relativeCharge
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) : ℤ :=
  (((TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularKronecker ℤ 2 c).hom
    (σ.relativeDiscClass Z h)).down

/-- The charge of a disc is the Kronecker pairing of the class with the relative class of the
disc. -/
theorem relativeCharge_def
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge c σ h =
      (((TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularKronecker ℤ 2 c).hom
        (σ.relativeDiscClass Z h)).down :=
  (rfl)

/-- The charge of a relative class is the Kronecker pairing of its pull-back along the disc with
the fundamental class of the disc along the preimage of {lean}`Z`. -/
theorem relativeCharge_eq_singularKronecker_singularCohomologyMap
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge c σ h =
      (((TopPair.ofSubset ((σ ⁻¹' Z)ᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom σ)
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 (subset_refl _)))) 2 c)).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h)).down := by
  rw [TopPair.singularKronecker_naturality, relativeCharge, ContinuousMap.relativeDiscClass,
    localHomologyMap_def, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The charge of the zero class vanishes. -/
@[simp]
theorem relativeCharge_zero (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (Z := Z) 0 σ h = 0 := by
  simp [relativeCharge]

/-- The charge is additive in the relative class. -/
@[simp]
theorem relativeCharge_add
    (c c' : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (c + c') σ h = relativeCharge c σ h + relativeCharge c' σ h := by
  simp [relativeCharge]

/-- The charge of the negated class is the negated charge. -/
@[simp]
theorem relativeCharge_neg
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (-c) σ h = -relativeCharge c σ h := by
  simp [relativeCharge]

/-- The charge of a difference of classes is the difference of their charges. -/
@[simp]
theorem relativeCharge_sub
    (c c' : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (c - c') σ h = relativeCharge c σ h - relativeCharge c' σ h := by
  simp [relativeCharge]

/-- The charge of an integer multiple of a class is that multiple of its charge. -/
@[simp]
theorem relativeCharge_zsmul (m : ℤ)
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (m • c) σ h = m * relativeCharge c σ h := by
  simp [relativeCharge]

/-- The charge of a finite sum of classes is the sum of their charges. -/
@[simp]
theorem relativeCharge_sum {ι : Type*} (s : Finset ι)
    (c : ι → (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (∑ i ∈ s, c i) σ h = ∑ i ∈ s, relativeCharge (c i) σ h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, relativeCharge_add, ih]

/-! ### The laws of the charge -/

section Laws

variable
  (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)

/-- *The vacuum law.* A disc missing {lean}`Z` has charge zero. -/
theorem relativeCharge_eq_zero {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (hZ : ∀ z, σ z ∉ Z) :
    relativeCharge c σ h = 0 := by
  rw [relativeCharge, σ.relativeDiscClass_eq_zero h hZ, map_zero, ULift.zero_down]

/-- *The homotopy law.* Discs joined by a homotopy whose total preimage of {lean}`Z` is compact have
the same charge. -/
theorem relativeCharge_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : relativeCharge c σ₀ h₀ = relativeCharge c σ₁ h₁ := by
  rw [relativeCharge, relativeCharge, ContinuousMap.relativeDiscClass_eq_of_homotopy F hF h₀ h₁]

/-- *The degree law.* For a proper reparametrization $`\theta : \mathbb{D} \to \mathbb{D}`, the
charge of $`\sigma \circ \theta` is $`\deg \theta` times that of {lean}`σ`, the degree being taken
for any orientation {lean}`o` of $`\mathbb{D}` on both sides. -/
theorem relativeCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ)
    (h' : IsCompact ((σ.comp θ) ⁻¹' Z)) :
    relativeCharge c (σ.comp θ) h' =
      o.degree o Complex.finrank_real_complex θ * relativeCharge c σ h := by
  rw [relativeCharge, relativeCharge, ContinuousMap.relativeDiscClass_comp o h hθ h', map_zsmul,
    ULift.smul_down, smul_eq_mul]

/-- *Additivity over embedded subdiscs.* Let $`e i : \mathbb{D} \to \mathbb{D}` be finitely many
orientation-preserving open embeddings with pairwise disjoint images containing $`\sigma^{-1}(Z)`,
as in {name}`ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding`. Then the charge of
{lean}`σ` is the sum of the charges of its restrictions $`\sigma \circ e i`. -/
theorem relativeCharge_eq_sum_of_isOpenEmbedding {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) (e : ι → C(𝔻, 𝔻)) (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, z ∈ range (e i)) (h' : ∀ i, IsCompact ((σ.comp (e i)) ⁻¹' Z)) :
    relativeCharge c σ h = ∑ i, relativeCharge c (σ.comp (e i)) (h' i) := by
  -- `ULift.down` is the linear equivalence `ULift.moduleEquiv`, so it commutes with finite sums.
  rw [relativeCharge_def,
    ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding h e he ho hdisj hcov h', map_sum,
    ← ULift.moduleEquiv_apply (R := ℤ), map_sum]
  simp only [ULift.moduleEquiv_apply, relativeCharge_def]

/-- *Additivity.* If finitely many disjoint round discs $`B(c_i, r_i) \subseteq \mathbb{D}` contain
$`\sigma^{-1}(Z)`, the charge of {lean}`σ` is the sum of the charges of its restrictions
$`\sigma \circ s_i` to them, where $`s_i` is {name}`TauCeti.Complex.UnitDisc.subdisc` applied to
$`c_i` and $`r_i`. -/
theorem relativeCharge_eq_sum {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    (a : ι → ℂ) (r : ι → ℝ) (ha : ∀ i, ‖a i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (a i) (r i)) (ball (a j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (a i) (r i))
    (h' : ∀ i, IsCompact ((σ.comp (subdisc (a i) (r i) (ha i) (hr i))) ⁻¹' Z)) :
    relativeCharge c σ h =
      ∑ i, relativeCharge c (σ.comp (subdisc (a i) (r i) (ha i) (hr i))) (h' i) :=
  relativeCharge_eq_sum_of_isOpenEmbedding c h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij))
    (fun z hz ↦ (hcov z hz).imp fun _ ↦ mem_range_subdisc.2) h'

/-- *Enlarging the set.* For $`Z \subseteq Z'`, a class $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})`
and its image in $`H^2(Y, Y \setminus Z'; \mathbb{Z})` under the map induced by the inclusion
$`(Y, Y \setminus Z') \longrightarrow (Y, Y \setminus Z)` give every disc the same charge. -/
theorem relativeCharge_singularCohomologyMap_ofSubsetMap {Z' : Set Y} (hZ : Z ⊆ Z')
    {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (h' : IsCompact (σ ⁻¹' Z')) :
    relativeCharge (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (compl_subset_compl.2 hZ)) 2 c) σ h' =
      relativeCharge c σ h := by
  rw [relativeCharge, relativeCharge, TopPair.singularKronecker_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply, ← localHomologyRestriction_def _ hZ,
    ContinuousMap.localHomologyRestriction_relativeDiscClass hZ h h']

end Laws

/-- *The charge of the unit disc in $`\mathbb{C}`.* The charge of the inclusion
$`\mathbb{D} \hookrightarrow \mathbb{C}` along the origin, for a class
$`\beta \in H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})`, is the pairing of {lean}`β`
with the local orientation of $`\mathbb{C}` at the origin, since the inclusion has local degree one
there. -/
theorem relativeCharge_coe_eq_singularKronecker_localOrientation
    (β : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (h : IsCompact ((⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0})) :
    relativeCharge β ⟨(↑), Complex.UnitDisc.continuous_coe⟩ h =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2 β).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  -- The inclusion `𝔻 → ℂ` has local degree one at the origin: it is the zero charge of the
  -- identity of `ℂ` along the unit disc.
  have hdeg : ((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).localDegree (complexHomologicalOrientation ℂ)
      Complex.finrank_real_complex ⟨(↑), Complex.UnitDisc.continuous_coe⟩ 0 = 1 := by
    have h := ContinuousMap.zeroCharge_eq_ite_norm_sub_lt (f := ContinuousMap.id ℂ)
      (σ := ⟨(↑), Complex.UnitDisc.continuous_coe⟩) (c := 0) (a := 0) one_pos fun z ↦ by simp
    rwa [sub_zero, norm_zero, ite_eq_left_iff.2 (fun h ↦ (h one_pos).elim),
      ContinuousMap.zeroCharge_eq_localDegree (complexHomologicalOrientation ℂ),
      ContinuousMap.id_comp] at h
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap,
    TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← localHomologyMap_def _ _ subset_rfl,
    ((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).localHomologyMap_fundamentalClassOn_preimage_singleton
      (complexHomologicalOrientation ℂ) Complex.finrank_real_complex _ h,
    hdeg, one_smul, complexHomologicalOrientation_complex_zero]

section Assignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y}

/-- *The positive cohomology assignment of a relative class.* A class
$`c \in H^2(Y, Y \setminus Z; \mathbb{Z})` whose charge is positive on every nonconstant
{lean}`J`-holomorphic disc meeting {lean}`Z` gives a positive cohomology assignment to {lean}`Z`,
the integer of a disc being its charge ({name}`TauCeti.relativeCharge`). -/
def PositiveCohomologyAssignment.ofRelativeClass
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < relativeCharge c σ h) :
    PositiveCohomologyAssignment J Z where
  charge σ h := relativeCharge c σ h
  charge_eq_zero _ h hZ := relativeCharge_eq_zero c h hZ
  charge_eq_of_homotopy F hF h₀ h₁ := relativeCharge_eq_of_homotopy c F hF h₀ h₁
  charge_comp o _ h _ hθ h' := relativeCharge_comp c o h hθ h'
  charge_eq_sum _ h a r ha hr hdisj hcov h' := relativeCharge_eq_sum c h a r ha hr hdisj hcov h'
  charge_pos σ h u hu hhol hnc hZ := hpos σ h u hu hhol hnc hZ

/-- The integer of a disc for the assignment of a relative class is its charge. -/
@[simp]
theorem PositiveCohomologyAssignment.charge_ofRelativeClass
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < relativeCharge c σ h)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    (PositiveCohomologyAssignment.ofRelativeClass c hpos).charge σ h = relativeCharge c σ h :=
  (rfl)

/-- *Sums of assignments of relative classes.* For classes
$`c(i) \in H^2(Y, Y \setminus \mathit{Zs}(i); \mathbb{Z})` of finitely many closed sets
$`\mathit{Zs}(i)` with positive charges, the integer of a disc for the sum of their assignments
({name}`TauCeti.PositiveCohomologyAssignment.sum`) is the charge of the sum of their images in
$`H^2(Y, Y \setminus \bigcup_i \mathit{Zs}(i); \mathbb{Z})`. -/
theorem PositiveCohomologyAssignment.charge_sum_ofRelativeClass {ι : Type*} [Fintype ι]
    {Zs : ι → Set Y}
    (c : ∀ i, (TopPair.ofSubset ((Zs i)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ i (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Zs i)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Zs i) → 0 < relativeCharge (c i) σ h)
    (hZ : ∀ i, IsClosed (Zs i)) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' ⋃ i, Zs i)) :
    (PositiveCohomologyAssignment.sum
      (fun i ↦ PositiveCohomologyAssignment.ofRelativeClass (c i) (hpos i)) hZ).charge σ h =
      relativeCharge (∑ i, TopPair.singularCohomologyMap (TopPair.ofSubsetMap
        (𝟙 (TopCat.of Y)) (compl_subset_compl.2 (subset_iUnion Zs i))) 2 (c i)) σ h := by
  rw [PositiveCohomologyAssignment.charge_sum, relativeCharge_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (relativeCharge_singularCohomologyMap_ofSubsetMap (c i) (subset_iUnion Zs i) _ h).symm

end Assignment

end TauCeti

/-! ### Zero charges of sections as charges of the relative Euler class -/

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, IsScalarTower ℝ ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- *Zero charges are charges of the relative Euler class.* Let {lean}`E` be a complex line bundle
with its canonical orientation as a real plane bundle and Thom class
$`U \in H^2(E, E_0; \mathbb{Z})`, and let $`\alpha : Y \to E` be continuous, with zero set
$`Z = \{y \mid \alpha(y) = 0\}`. For a disc {lean}`σ` with compact $`\sigma^{-1}(Z)`, the zero
charge of {lean}`σ` for {lean}`α` is the charge of the relative Euler class
$`\alpha^* U \in H^2(Y, Y \setminus Z; \mathbb{Z})`, the pull-back of $`U` along
$`\alpha : (Y, Y \setminus Z) \longrightarrow (E, E_0)`. -/
theorem sectionZeroCharge_eq_relativeCharge (α : C(Y, TotalSpace ℂ E)) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) :
    α.sectionZeroCharge σ =
      relativeCharge (TopPair.singularCohomologyMap (thomPairMapOfNeZero α fun _ hy ↦ hy) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex)) σ h := by
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap,
    ← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq α _ σ _ rfl fun _ hz ↦ hz]
  exact α.sectionZeroCharge_eq_kronecker_thomClass h

/-- *Zero charges are charges of a relative Euler class along any set containing the zeros.* Let
$`\alpha : Y \to E` be continuous and nonzero off a set {lean}`S`. For a disc {lean}`σ` with compact
$`\sigma^{-1}(S)`, the zero charge of {lean}`σ` for {lean}`α` is the charge of the relative Euler
class $`\alpha^* U \in H^2(Y, Y \setminus S; \mathbb{Z})`, the pull-back of the Thom class along
$`\alpha : (Y, Y \setminus S) \longrightarrow (E, E_0)`. For {lean}`S` the zero set of {lean}`α`
this is {name}`ContinuousMap.sectionZeroCharge_eq_relativeCharge`. -/
theorem sectionZeroCharge_eq_relativeCharge_of_ne_zero (α : C(Y, TotalSpace ℂ E)) {S : Set Y}
    (hS : ∀ y ∉ S, (α y).snd ≠ 0) {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' S)) :
    α.sectionZeroCharge σ =
      relativeCharge (TopPair.singularCohomologyMap (thomPairMapOfNeZero α hS) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex)) σ h := by
  have hZS : {y | (α y).snd = 0} ⊆ S := fun y hy ↦ by_contra fun hyS ↦ hS y hyS hy
  -- The zeros of `α ∘ σ` form a closed subset of the compact set `σ⁻¹(S)`.
  have hZ : IsCompact (σ ⁻¹' {y | (α y).snd = 0}) :=
    h.of_isClosed_subset (α.continuous.isClosed_setOf_snd_eq_zero.preimage σ.continuous)
      (preimage_mono hZS)
  rw [α.sectionZeroCharge_eq_relativeCharge hZ,
    ← relativeCharge_singularCohomologyMap_ofSubsetMap _ hZS hZ h,
    ← TopPair.singularCohomologyMap_comp_apply]
  -- Both classes pull back the Thom class; it remains to compare the maps of pairs.
  exact congrArg (fun g ↦ relativeCharge (TopPair.singularCohomologyMap g 2 _) σ h)
    (ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq α _ (ContinuousMap.id Y) _ α.comp_id hS)

end ContinuousMap
