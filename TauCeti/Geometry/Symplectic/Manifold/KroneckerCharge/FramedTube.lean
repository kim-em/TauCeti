/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.Cap
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative classes on the cores of framed tubes are determined by their charges

Let $`\tau : S \times \mathbb{C} \to Y` be a framed tube around $`f : S \to Y`
({name}`TauCeti.IsFramedTube`) whose core $`f(S)` is closed, as it is when $`S` is compact and $`Y`
Hausdorff. Its *normal discs* $`z \mapsto \tau (x, z)`, for $`x \in S`
({forward}`TauCeti.IsFramedTube.normalDisc`), meet the core exactly at their centre, so every class
$`c \in H^2(Y, Y \setminus f(S); \mathbb{Z})` has a charge on each of them
({name}`TauCeti.relativeCharge`, the relative Euler degree of $`c` along the disc). This file shows
that these charges determine $`c`, and computes $`c` from them.

* *The charge of a normal disc is read on the fibre.* The tube is a map of pairs from the Thom pair
  $`(S \times \mathbb{C}, S \times (\mathbb{C} \setminus \{0\}))` of the product bundle to
  $`(Y, Y \setminus f(S))`, and the normal disc at $`x` is the unit disc of the fibre over $`x`. So
  the charge of $`c` on it is the charge on the unit disc of $`\mathbb{C}` of the restriction of
  $`c` to the fibre pair $`(\mathbb{C}, \mathbb{C} \setminus \{0\})` over $`x`
  ({name}`TauCeti.IsFramedTube.framingPairMap`), that is, its pairing with the local orientation of
  $`\mathbb{C}` ({name}`TauCeti.relativeCharge_coe_eq_singularKronecker_localOrientation`,
  {forward}`TauCeti.IsFramedTube.relativeCharge_normalDisc_eq_singularKronecker`).
* *Classes are determined by their charges on normal discs.* By excision along the open tube,
  $`H^2(Y, Y \setminus f(S))` is the second cohomology of the Thom pair of the product bundle, whose
  classes are determined on the fibres ({name}`TauCeti.singularCohomology_prodThomPair_ext`), and a
  class of $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` is determined by its pairing
  with the local orientation. Hence two classes with the same charges on all normal discs are equal
  ({forward}`TauCeti.IsFramedTube.singularCohomology_ext_relativeCharge`).
* *Charges are constant along a connected core.* A path in $`S` moves one normal disc to another
  through discs meeting the core only at their centres, so when $`S` is path-connected every
  normal disc has the same charge ({forward}`TauCeti.IsFramedTube.relativeCharge_normalDisc_eq`).
* *The Thom class of the tube has charge one.* Assume now that $`S` is compact and $`Y` Hausdorff,
  so that the collapse below is defined. Let $`\theta` be a class of
  $`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` restricting to the generator of
  $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation,
  and $`c_{\tau} : (Y, Y \setminus f(S)) \to (\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` the
  Pontryagin–Thom collapse of the tube. Then $`c_{\tau}^* \theta` has charge $`1` on every normal
  disc
  ({forward}`TauCeti.IsFramedTube.relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap`),
  since the collapse reads on the normal disc as the inclusion of the unit disc into $`\mathbb{C}`.

Consequently, for a compact path-connected $`S` and a Hausdorff $`Y`, every class of
$`H^2(Y, Y \setminus f(S); \mathbb{Z})` is its charge on any normal disc times the Thom class
$`c_{\tau}^* \theta` ({forward}`TauCeti.IsFramedTube.eq_relativeCharge_normalDisc_smul`).

*Finitely many tubes.* Let $`\tau i : S i \times \mathbb{C} \to Y` be framed tubes around
path-connected compact cores $`f_i(S_i)` in a Hausdorff space, the image of each tube missing the
cores of the others, and let $`Z = \bigcup_i f_i(S_i)`. A relative class supported on $`Z` splits as
a sum of classes supported on the separate cores
({name}`TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`), and the normal
discs of one tube miss the other cores. So every $`c \in H^2(Y, Y \setminus Z; \mathbb{Z})` is

$`c = \sum_i m_i \cdot c_{\tau i}^* \theta`, $`m_i` the charge of $`c` on a normal disc of $`\tau i`

({forward}`TauCeti.eq_sum_relativeCharge_normalDisc_smul`), and its image in $`H^2(Y; \mathbb{Z})`
is the same sum of the absolute Thom classes of the tubes
({forward}`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul`). The Thom class of
$`\tau i` has charge $`1` on the normal discs of $`\tau i` and charge $`0` on those of the other
tubes
({forward}`TauCeti.relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self`,
{forward}`TauCeti.relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne`), so the charges
of $`c` are constant along each core ({forward}`TauCeti.relativeCharge_normalDisc_iUnion_eq`).

For a complex line bundle with a section whose zero set is $`Z`, given framed tubes as above around
the components of $`Z`, the relative Euler class of the section has as charges the zero charges of
the section ({name}`ContinuousMap.sectionZeroCharge_eq_relativeCharge`), and its image in
$`H^2(Y; \mathbb{Z})` is the Euler class. Combining this with the results above expresses the Euler
class as the sum of the Thom classes of the tubes, each weighted by the winding number of the
section around the corresponding component
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass")}`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`).

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood).
-/

public section

noncomputable section

open CategoryTheory Function Set Topology AlgebraicTopology TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace TauCeti

namespace IsFramedTube

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {f : S → Y} {τ : S × ℂ → Y}

/-! ### Normal discs -/

/-- The *normal disc* of a framed tube $`\tau : S \times \mathbb{C} \to Y` at $`x \in S`: the unit
disc $`z \mapsto \tau (x, z)` of the fibre of the tube over {lean}`x`. It meets the core $`f(S)`
only at its centre ({forward}`TauCeti.IsFramedTube.preimage_normalDisc_range`). -/
def normalDisc (h : IsFramedTube f τ) (x : S) : C(𝔻, Y) :=
  (h.framing x).comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩

/-- The normal disc at {lean}`x` sends {lean}`z` to {lean}`τ (x, z)`. -/
@[simp]
theorem normalDisc_apply (h : IsFramedTube f τ) (x : S) (z : 𝔻) :
    h.normalDisc x z = τ (x, (z : ℂ)) :=
  h.framing_apply x z

/-- A normal disc meets the core exactly at its centre. -/
theorem preimage_normalDisc_range (h : IsFramedTube f τ) (x : S) :
    h.normalDisc x ⁻¹' range f = {0} := by
  ext z
  rw [mem_preimage, normalDisc_apply, h.apply_mem_range_iff, Complex.UnitDisc.coe_eq_zero,
    mem_singleton_iff]

/-- A normal disc meets the core in a compact set. -/
theorem isCompact_preimage_normalDisc_range (h : IsFramedTube f τ) (x : S) :
    IsCompact (h.normalDisc x ⁻¹' range f) := by
  rw [h.preimage_normalDisc_range]
  exact isCompact_singleton

/-! ### The charge of a normal disc -/

/-- The framed tube as a map of pairs from the Thom pair
$`(S \times \mathbb{C}, S \times (\mathbb{C} \setminus \{0\}))` of the product bundle to
$`(Y, Y \setminus f(S))`. -/
private def prodThomPairTubeMap (h : IsFramedTube f τ) :
    prodThomPair S ℂ ⟶ TopPair.ofSubset (X := TopCat.of Y) (range f)ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨τ, h.isOpenEmbedding.continuous⟩) fun ⟨_, _⟩ hp hpf ↦ hp <|
    h.apply_mem_range_iff.1 <| by
      simpa only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk] using hpf

/-- The tube restricted to the fibre pair over {lean}`x` is the framing at {lean}`x`. -/
private theorem prodThomPairFiberMap_comp_prodThomPairTubeMap (h : IsFramedTube f τ) (x : S) :
    prodThomPairFiberMap ℂ x ≫ h.prodThomPairTubeMap = h.framingPairMap x :=
  TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun v ↦ by
    simp only [prodThomPairTubeMap, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      prodThomPairFiberMap_fst_apply, framingPairMap_fst, ConcreteCategory.hom_ofHom,
      framing_apply]
    exact TopPair.ofSubsetMap_fst_apply _ _ _)

/-- By excision along the open tube, pulling back to the Thom pair of the product bundle is an
isomorphism on relative cohomology. -/
private theorem isIso_singularCohomologyMap_prodThomPairTubeMap (h : IsFramedTube f τ)
    (hf : IsClosed (range f)) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) h.prodThomPairTubeMap 2) :=
  TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding
    (f := TopCat.ofHom ⟨τ, h.isOpenEmbedding.continuous⟩) (S := {p : S × ℂ | p.2 ≠ 0})
    (T := (range f)ᶜ) h.isOpenEmbedding _
    (fun ⟨_, _⟩ hp hp0 ↦ hp <| by
      simpa only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk] using
        h.apply_mem_range_iff.2 hp0)
    hf.isOpen_compl
    (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := not_not.1 hy
      exact ⟨(x, 0), h.apply_zero x⟩) 2

/-- The charge of a class of $`(\mathbb{C}, \mathbb{C} \setminus \{0\})` on the unit disc
$`\mathbb{D} \hookrightarrow \mathbb{C}`, written as a pairing with the fundamental class of the
disc along any set {lean}`A` equal to its centre. This transports
{name}`TauCeti.relativeCharge_eq_singularKronecker_singularCohomologyMap` along the equation for
{lean}`A`: the preimage of the core under a normal disc is the centre of the disc only
propositionally. -/
private theorem singularKronecker_ofSubsetMap_coe {A : Set 𝔻}
    (hA : A = (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0}) (hAc : IsCompact A)
    (hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) Aᶜ
      ({0}ᶜ : Set (TopCat.of ℂ)))
    (β : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (((TopPair.ofSubset (Aᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap
          (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps) 2 β)).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex hAc)).down =
      relativeCharge β ⟨(↑), Complex.UnitDisc.continuous_coe⟩ (hA ▸ hAc) := by
  subst hA
  exact (relativeCharge_eq_singularKronecker_singularCohomologyMap _ _ _).symm

variable (a : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
  (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)

/-- *The charge of a normal disc is read on the fibre.* The charge of a class
$`a \in H^2(Y, Y \setminus f(S); \mathbb{Z})` on the normal disc at {lean}`x` is the pairing of the
restriction of {lean}`a` to the fibre pair $`(\mathbb{C}, \mathbb{C} \setminus \{0\})` over
{lean}`x` with the local orientation of $`\mathbb{C}`. -/
theorem relativeCharge_normalDisc_eq_singularKronecker (h : IsFramedTube f τ) (x : S) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (h.framingPairMap x) 2 a)).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  have hA : h.normalDisc x ⁻¹' range f =
      (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0} := by
    rw [h.preimage_normalDisc_range]
    ext z
    simp
  have hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩)
      (h.normalDisc x ⁻¹' range f)ᶜ ({0}ᶜ : Set (TopCat.of ℂ)) := by
    rw [hA, ← preimage_compl, ConcreteCategory.hom_ofHom]
    exact mapsTo_preimage _ _
  -- The normal disc, as a map of pairs, is the inclusion of the unit disc into the fibre over `x`,
  -- followed by the framing.
  have hfac : TopPair.ofSubsetMap (TopCat.ofHom (h.normalDisc x))
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 (subset_refl _))) =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps ≫
        h.framingPairMap x :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun _ ↦ by
      simp [TopPair.Hom.fst_comp])
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap, hfac,
    TopPair.singularCohomologyMap_comp_apply, singularKronecker_ofSubsetMap_coe hA,
    relativeCharge_coe_eq_singularKronecker_localOrientation]

/-- *Classes on the core of a framed tube are determined by their charges.* Two classes of
$`H^2(Y, Y \setminus f(S); \mathbb{Z})` with the same charge on every normal disc of a framed tube
around {lean}`f` with closed core are equal. -/
theorem singularCohomology_ext_relativeCharge (h : IsFramedTube f τ) (hf : IsClosed (range f))
    {a₁ a₂ : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (ha : ∀ x, relativeCharge a₁ (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a₂ (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x)) :
    a₁ = a₂ := by
  have := h.isIso_singularCohomologyMap_prodThomPairTubeMap hf
  refine (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    h.prodThomPairTubeMap 2)).1 ?_
  -- Classes of the Thom pair in the top degree are determined on the fibres.
  refine singularCohomology_prodThomPair_ext_of_finrank_eq Complex.finrank_real_complex fun x ↦ ?_
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    h.prodThomPairFiberMap_comp_prodThomPairTubeMap]
  refine Complex.orientation.localCohomology_ext Complex.finrank_real_complex (ULift.ext ?_)
  have hx := ha x
  rwa [relativeCharge_normalDisc_eq_singularKronecker,
    relativeCharge_normalDisc_eq_singularKronecker] at hx

/-- *Charges are constant along paths in the core.* Normal discs at points {lean}`x` and {lean}`y`
of {lean}`S` joined by a path have the same charge for every class: the path moves one disc to the
other through normal discs, which meet the core only at their centres. -/
theorem relativeCharge_normalDisc_eq_of_joined (h : IsFramedTube f τ) {x y : S}
    (hxy : Joined x y) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a (h.normalDisc y) (h.isCompact_preimage_normalDisc_range y) := by
  let γ := hxy.somePath
  let F : (h.normalDisc x).Homotopy (h.normalDisc y) :=
    { toFun := fun p ↦ τ (γ p.1, (p.2 : ℂ))
      continuous_toFun := h.isOpenEmbedding.continuous.comp
        ((γ.continuous.comp continuous_fst).prodMk
          (Complex.UnitDisc.continuous_coe.comp continuous_snd))
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp }
  refine relativeCharge_eq_of_homotopy a F ?_ _ _
  -- The homotopy meets the core exactly along the centres of the discs.
  have hF : (F : unitInterval × 𝔻 → Y) ⁻¹' range f = univ ×ˢ {0} := by
    ext p
    -- The homotopy at time `t` is the normal disc at `γ t`.
    have hp : F p = h.normalDisc (γ p.1) p.2 := (h.normalDisc_apply _ _).symm
    rw [mem_preimage, hp, ← mem_preimage, h.preimage_normalDisc_range]
    simp
  rw [hF]
  exact isCompact_univ.prod isCompact_singleton

/-- *Charges are constant along a path-connected core.* When {lean}`S` is path-connected, all normal
discs of a framed tube around {lean}`f` have the same charge for every class. -/
theorem relativeCharge_normalDisc_eq [PathConnectedSpace S] (h : IsFramedTube f τ) (x y : S) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a (h.normalDisc y) (h.isCompact_preimage_normalDisc_range y) :=
  h.relativeCharge_normalDisc_eq_of_joined a (PathConnectedSpace.joined x y)

variable [CompactSpace S] [T2Space Y]

/-- *The Thom class of a framed tube has charge one.* Let {lean}`θ` be a class of
$`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` restricting to the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation. Its
pull-back along the Pontryagin–Thom collapse
$`(Y, Y \setminus f(S)) \to (\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` of a framed tube has charge
$`1` on every normal disc of the tube, since the collapse reads on the normal disc as the inclusion
of the unit disc into $`\mathbb{C}`. -/
theorem relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap
    (h : IsFramedTube f τ)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : S) :
    relativeCharge (TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ)
      (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) = 1 := by
  rw [relativeCharge_normalDisc_eq_singularKronecker, ← TopPair.singularCohomologyMap_comp_apply,
    h.framingPairMap_comp_pontryaginThomCollapsePairMap, hθ,
    Orientation.kronecker_localCohomologyClass, ULift.one_down]

/-- *A class on the core of a framed tube is a multiple of its Thom class.* Let {lean}`S` be compact
and path-connected and {lean}`Y` Hausdorff, and let {lean}`θ` be a class of
$`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` restricting to the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation.
Every class $`a \in H^2(Y, Y \setminus f(S); \mathbb{Z})` is its charge on any normal disc of the
tube times the pull-back of {lean}`θ` along the Pontryagin–Thom collapse of the tube. -/
theorem eq_relativeCharge_normalDisc_smul [PathConnectedSpace S] (h : IsFramedTube f τ)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : S) :
    a = relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) •
      TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ := by
  refine h.singularCohomology_ext_relativeCharge h.isClosed_range fun y ↦ ?_
  rw [relativeCharge_zsmul, h.relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap hθ,
    mul_one, h.relativeCharge_normalDisc_eq a x y]

end IsFramedTube

/-! ### Finitely many tubes -/

section Family

variable {Y : Type} [TopologicalSpace Y] {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  {f : ∀ i, S i → Y} {τ : ∀ i, S i × ℂ → Y}

/-- A normal disc of one of a family of framed tubes, the image of each tube missing the cores of
the others, meets the union of their cores exactly at its centre. -/
theorem preimage_normalDisc_iUnion_range (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j))) (i : ι) (x : S i) :
    (h i).normalDisc x ⁻¹' ⋃ j, range (f j) = {0} := by
  rw [preimage_iUnion, ← (h i).preimage_normalDisc_range x]
  refine subset_antisymm (iUnion_subset fun j ↦ ?_) (subset_iUnion_of_subset i subset_rfl)
  obtain rfl | hji := eq_or_ne j i
  · exact subset_rfl
  -- The normal disc of the tube `i` lies in its image, which misses the core of the tube `j`.
  rintro z ⟨y, hy⟩
  exact ((hd hji.symm).ne_of_mem ⟨(x, (z : ℂ)), rfl⟩ ⟨y, rfl⟩
    (((h i).normalDisc_apply x z).symm.trans hy.symm)).elim

/-- A normal disc of one of a family of framed tubes, the image of each tube missing the cores of
the others, meets the union of their cores in a compact set. -/
theorem isCompact_preimage_normalDisc_iUnion_range
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (i : ι) (x : S i) : IsCompact ((h i).normalDisc x ⁻¹' ⋃ j, range (f j)) := by
  rw [preimage_normalDisc_iUnion_range h hd]
  exact isCompact_singleton

/-- *A class on one core has charge zero on the normal discs of the other tubes.* For a family of
framed tubes {lean}`τ i`, the image of each tube missing the cores of the others, $`j \ne i` and a
class $`a \in H^2(Y, Y \setminus f_j(S_j); \mathbb{Z})`, the restriction of {lean}`a` to
$`H^2(Y, Y \setminus \bigcup_k f_k(S_k); \mathbb{Z})` has charge $`0` on every normal disc of
{lean}`τ i`, which misses the core of {lean}`τ j`. -/
theorem relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j))) {i j : ι} (hij : i ≠ j)
    (a : (TopPair.ofSubset ((range (f j))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : S i) :
    relativeCharge (TopCat.singularCohomologyComplRestrict _ ℤ _
        (subset_iUnion (fun i ↦ range (f i)) j) 2 a)
      ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) = 0 := by
  -- The normal disc of `τ i` lies in the image of `τ i`, which misses the core of `τ j`.
  have hmiss : ∀ z, (h i).normalDisc x z ∉ range (f j) := fun z hz ↦
    (hd hij).ne_of_mem ⟨(x, (z : ℂ)), rfl⟩ hz ((h i).normalDisc_apply x z).symm
  have hcpt : IsCompact ((h i).normalDisc x ⁻¹' range (f j)) := by
    rw [eq_empty_of_forall_notMem (s := (h i).normalDisc x ⁻¹' range (f j)) hmiss]
    exact isCompact_empty
  exact (relativeCharge_singularCohomologyMap_ofSubsetMap _
    (subset_iUnion (fun k ↦ range (f k)) j) hcpt _).trans (relativeCharge_eq_zero _ hcpt hmiss)

variable [T2Space Y] [Fintype ι] [∀ i, CompactSpace (S i)] [∀ i, PathConnectedSpace (S i)]

/-- *A class on the cores of framed tubes is the sum of their Thom classes weighted by its charges.*
Let $`\tau i : S i \times \mathbb{C} \to Y` be finitely many framed tubes around compact
path-connected cores $`f_i(S_i)` in a Hausdorff space {lean}`Y`, the image of each tube missing the
cores of the others, and let {lean}`θ` be a class of $`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)`
restricting to the generator of $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected
by the complex orientation. Every class $`c \in H^2(Y, Y \setminus \bigcup_i f_i(S_i); \mathbb{Z})`
is the sum over $`i` of its charge on a normal disc of $`\tau i`, at any point $`x_i`, times the
pull-back of {lean}`θ` along the Pontryagin–Thom collapse of $`\tau i`, restricted to
$`H^2(Y, Y \setminus \bigcup_i f_i(S_i); \mathbb{Z})`. -/
theorem eq_sum_relativeCharge_normalDisc_smul (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : ∀ i, S i) :
    c = ∑ i, relativeCharge c ((h i).normalDisc (x i))
        (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) •
      TopCat.singularCohomologyComplRestrict _ ℤ _ (subset_iUnion (fun i ↦ range (f i)) i) 2
        (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ) := by
  -- The cores are disjoint, since each lies in the image of its tube.
  have hdf : Pairwise (Disjoint on fun i ↦ range (f i)) := fun i j hij ↦
    (hd hij).mono_left (range_subset_iff.2 fun y ↦ mem_range.2 ⟨(y, 0), (h i).apply_zero y⟩)
  -- First `c` is a sum of classes `a i` supported on the separate cores.
  obtain ⟨a, rfl⟩ := TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint
    (fun i ↦ (h i).isClosed_range) hdf c
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- On the normal disc of the tube `i`, the sum only sees `a i`.
  have hsub (j : ι) : (h i).normalDisc (x i) ⁻¹' range (f j) ⊆ {0} := by
    rw [← preimage_normalDisc_iUnion_range h hd i (x i)]
    exact preimage_mono (subset_iUnion (fun j ↦ range (f j)) j)
  have hcpt (j : ι) : IsCompact ((h i).normalDisc (x i) ⁻¹' range (f j)) :=
    ((finite_singleton 0).subset (hsub j)).isCompact
  have hcharge : relativeCharge (∑ j, TopCat.singularCohomologyComplRestrict _ ℤ _
      (subset_iUnion (fun i ↦ range (f i)) j) 2 (a j)) ((h i).normalDisc (x i))
      (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) =
      relativeCharge (a i) ((h i).normalDisc (x i))
        ((h i).isCompact_preimage_normalDisc_range _) := by
    rw [relativeCharge_sum, Finset.sum_eq_single i]
    · exact relativeCharge_singularCohomologyMap_ofSubsetMap (a i)
        (subset_iUnion (fun j ↦ range (f j)) i) (hcpt i) _
    · exact fun j _ hji ↦
        relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne h hd hji.symm (a j) (x i)
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [hcharge, ← map_zsmul, ← (h i).eq_relativeCharge_normalDisc_smul (a i) hθ (x i)]

omit [Fintype ι] [∀ i, PathConnectedSpace (S i)] in
/-- *The Thom class of a tube has charge one on its own normal discs.* Under the hypotheses of
{name}`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, the pull-back of {lean}`θ` along the
Pontryagin–Thom collapse of {lean}`τ i`, restricted to
$`H^2(Y, Y \setminus \bigcup_j f_j(S_j); \mathbb{Z})`, has charge $`1` on every normal disc of
{lean}`τ i`. -/
theorem relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (i : ι) (x : S i) :
    relativeCharge (TopCat.singularCohomologyComplRestrict _ ℤ _
        (subset_iUnion (fun i ↦ range (f i)) i) 2
        (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ))
      ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) = 1 :=
  (relativeCharge_singularCohomologyMap_ofSubsetMap _ (subset_iUnion (fun j ↦ range (f j)) i)
    ((h i).isCompact_preimage_normalDisc_range x) _).trans
    ((h i).relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap hθ x)

omit [Fintype ι] in
/-- *Charges are constant along each core of a family of tubes.* Under the hypotheses of
{name}`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, a class
$`c \in H^2(Y, Y \setminus \bigcup_i f_i(S_i); \mathbb{Z})` has the same charge on all normal discs
of each tube {lean}`τ i`. -/
theorem relativeCharge_normalDisc_iUnion_eq [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (i : ι) (x y : S i) :
    relativeCharge c ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) =
      relativeCharge c ((h i).normalDisc y)
        (isCompact_preimage_normalDisc_iUnion_range h hd i y) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  obtain ⟨x₀⟩ : Nonempty (∀ j, S j) := ⟨fun j ↦ (PathConnectedSpace.nonempty (X := S j)).some⟩
  -- On each normal disc of `τ i`, the expansion of `c` in Thom classes picks out the coefficient
  -- of `τ i`, which does not depend on the disc.
  have key (z : S i) :
      relativeCharge c ((h i).normalDisc z) (isCompact_preimage_normalDisc_iUnion_range h hd i z) =
        relativeCharge c ((h i).normalDisc (x₀ i))
          (isCompact_preimage_normalDisc_iUnion_range h hd i (x₀ i)) := by
    conv_lhs => rw [eq_sum_relativeCharge_normalDisc_smul h hd hθ c x₀]
    rw [relativeCharge_sum, Finset.sum_eq_single i]
    · rw [relativeCharge_zsmul,
        relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self h hd hθ,
        mul_one]
    · intro j _ hji
      rw [relativeCharge_zsmul,
        relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne h hd hji.symm, mul_zero]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [key x, key y]

/-- *The absolute class of a relative class on the cores of framed tubes.* Under the hypotheses of
{name}`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, the image in $`H^2(Y; \mathbb{Z})` of a class
$`c \in H^2(Y, Y \setminus \bigcup_i f_i(S_i); \mathbb{Z})` is the sum over $`i` of its charge on a
normal disc of $`\tau i` times the pull-back of {lean}`θ` along the Pontryagin–Thom collapse
$`Y \to \mathbb{C}^+` of $`\tau i`, the Thom class of the tube. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : ∀ i, S i) :
    (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((h i).normalDisc (x i))
          (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  conv_lhs => rw [eq_sum_relativeCharge_normalDisc_smul h hd hθ c x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
    (h i).singularCohomologyπ_singularCohomologyMap_pontryaginThomCollapsePairMap]

end Family

end TauCeti
