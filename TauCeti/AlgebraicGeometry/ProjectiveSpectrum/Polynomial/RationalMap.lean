/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational maps of projective space given by forms

Let $`R` be a commutative ring and let $`F = (F_i)_{i \in I}` be homogeneous polynomials of a common
degree $`a` in the variables $`(x_j)_{j \in J}`. On the open complement
$`D_+(F) = \bigcup_i D_+(F_i)` of their common zero locus, the sections $`F_i` of $`\mathcal{O}(a)`
generate, so they define a morphism $`D_+(F) \longrightarrow \mathbb{P}^I_R` to polynomial
projective space; on $`D_+(F_i)` it pulls the coordinate ratio $`X_j / X_i` back to $`F_j / F_i`.
When $`D_+(F)` is dense, for instance when $`R` is a domain and some $`F_i` is nonzero, this
morphism is a rational map $`[F] : \mathbb{P}^J_R \dashrightarrow \mathbb{P}^I_R` over $`R`.

Two families $`F` and $`G` with $`F_i G_j = F_j G_i` for all $`i, j` define the same rational map.
In particular a common factor can be cancelled, $`[h F] = [F]`, and the coordinates define the
identity, $`[x_0 : \cdots : x_d] = id`. These are the rational self-maps $`[F_0 : \cdots : F_d]` of
$`\mathbb{P}^d` whose degrees and dynamical degrees are computed from their forms.

## Main definitions

* {forward}`AlgebraicGeometry.Proj.formsDomain` of $`F`: the open $`D_+(F) = \bigcup_i D_+(F_i)`,
  the complement of the common zero locus of the forms.
* {forward}`AlgebraicGeometry.Proj.homOfForms` of $`F`: the morphism
  $`D_+(F) \longrightarrow \mathbb{P}^I_R` given by the sections $`F_i` of $`\mathcal{O}(a)`.
* {forward}`AlgebraicGeometry.Proj.rationalMapOfForms` of $`F`: the rational map
  $`[F] : \mathbb{P}^J_R \dashrightarrow \mathbb{P}^I_R`.

## Main results

* {forward}`AlgebraicGeometry.Proj.homOfForms_appLE_awayXRatio`:
  {forward}`AlgebraicGeometry.Proj.homOfForms` of $`F` pulls $`X_j / X_i` back to $`F_j / F_i` on
  $`D_+(F_i)`.
* {forward}`AlgebraicGeometry.Proj.rationalMapOfForms_toPartialMap_restrict_hom`: on a reduced
  $`\mathbb{P}^J_R`, $`[F]` restricted to $`D_+(F)` is {forward}`AlgebraicGeometry.Proj.homOfForms`
  of $`F`.
* {forward}`AlgebraicGeometry.Proj.rationalMapOfForms_eq_of_mul_eq_mul`: proportional families of
  forms define the same rational map.
* {forward}`AlgebraicGeometry.Proj.rationalMapOfForms_mul` and
  {forward}`AlgebraicGeometry.Proj.rationalMapOfForms_X`: $`[h F] = [F]` and
  $`[x_0 : \cdots : x_d] = id`.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter II, Theorem 7.1 and Example 7.1.1.
* [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1, for
  rational self-maps of projective space given by forms of one degree.
-/

public section

open CategoryTheory HomogeneousLocalization
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

noncomputable section

namespace AlgebraicGeometry.Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R I J : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule I R

section Forms

variable {a : ℕ} (F : I → MvPolynomial.homogeneousSubmodule J R a)

/-- The open $`D_+(F) = \bigcup_i D_+(F_i)` of polynomial projective space on which a family of
forms does not vanish simultaneously. -/
def formsDomain (F : I → MvPolynomial.homogeneousSubmodule J R a) : (Proj 𝒜).Opens :=
  ⨆ i, basicOpen 𝒜 (F i : MvPolynomial J R)

theorem formsDomain_def : formsDomain F = ⨆ i, basicOpen 𝒜 (F i : MvPolynomial J R) := (rfl)

/-- $`D_+(F)` is the complement of the common zero locus of the forms: a point lies in it exactly
when some $`F_i` is not in its homogeneous prime. -/
@[simp]
theorem mem_formsDomain_iff (x : Proj 𝒜) :
    x ∈ formsDomain F ↔ ∃ i, (F i : MvPolynomial J R) ∉ x.asHomogeneousIdeal := by
  simp only [formsDomain, TopologicalSpace.Opens.mem_iSup, mem_basicOpen]

theorem basicOpen_le_formsDomain (i : I) : basicOpen 𝒜 (F i : MvPolynomial J R) ≤ formsDomain F :=
  le_iSup (fun i ↦ basicOpen 𝒜 (F i : MvPolynomial J R)) i

/-- If some form $`F_i` over a domain is nonzero, $`D_+(F)` is dense. -/
theorem dense_formsDomain [IsDomain R] (hF : F ≠ 0) : Dense (formsDomain F : Set (Proj 𝒜)) := by
  obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := Function.ne_iff.mp hF
  exact (dense_basicOpen_of_isDomain 𝒜 fun h ↦ hi (Subtype.ext h)).mono
    (basicOpen_le_formsDomain F i)

/-- Multiplying the forms by a common form {lean}`h` cuts $`D_+(F)` down to $`D_+(h) \cap D_+(F)`.
-/
theorem formsDomain_mul {b : ℕ} (h : MvPolynomial.homogeneousSubmodule J R b) :
    formsDomain (fun i ↦ (⟨h * F i, SetLike.mul_mem_graded h.property (F i).property⟩ :
      MvPolynomial.homogeneousSubmodule J R (b + a))) =
      basicOpen 𝒜 (h : MvPolynomial J R) ⊓ formsDomain F := by
  simp only [formsDomain_def, basicOpen_mul, inf_iSup_eq]

/-- The coordinates $`X_i` do not vanish simultaneously: their domain is all of $`\mathbb{P}^I_R`.
-/
@[simp]
theorem formsDomain_X :
    formsDomain (fun i : I ↦ (⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ :
      MvPolynomial.homogeneousSubmodule I R 1)) = ⊤ :=
  iSup_basicOpen_X_eq_top R I

/-- The domain of the coordinates $`X_i` is dense. -/
theorem dense_formsDomain_X :
    Dense (formsDomain (fun i : I ↦ (⟨MvPolynomial.X i,
      MvPolynomial.X_mem_homogeneousSubmodule i⟩ : MvPolynomial.homogeneousSubmodule I R 1)) :
        Set (Proj ℬ)) := by
  simp only [formsDomain_X, TopologicalSpace.Opens.coe_top, dense_univ]

/-- The opens $`D_+(F_i)` cover $`D_+(F)`. -/
theorem iSup_formsDomain_ι_preimage_basicOpen_eq_top :
    ⨆ i, (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, ← formsDomain_def, Scheme.Opens.ι_preimage_self]

/-- The sections $`F_i` of $`\mathcal{O}(a)` generate the pullback of $`\mathcal{O}(a)` to
$`D_+(F)`. -/
theorem iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top :
    ⨆ i, ((Scheme.Modules.pullback (formsDomain F).ι).obj
        (twistingSheaf 𝒜 a)).nonvanishingLocus
      ((formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
        (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i))) = ⊤ := by
  simp only [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top,
    twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
      MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R J)]
  exact iSup_formsDomain_ι_preimage_basicOpen_eq_top F

/-- The morphism $`D_+(F) \longrightarrow \mathbb{P}^I_R` defined by forms $`F_i` of a common degree
{lean}`a`: the projective map of the sections $`F_i` of $`\mathcal{O}(a)`, which generate it on
$`D_+(F)`. -/
def homOfForms (F : I → MvPolynomial.homogeneousSubmodule J R a) :
    (formsDomain F).toScheme ⟶ Proj ℬ :=
  InvertibleSheaf.projectiveMap
    ((InvertibleSheaf.pullback (formsDomain F).ι).obj
      ⟨twistingSheaf 𝒜 a, inferInstance⟩)
    (fun i ↦ (formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
      (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i)))
    ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
    (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F)

theorem homOfForms_def :
    homOfForms F = InvertibleSheaf.projectiveMap
      ((InvertibleSheaf.pullback (formsDomain F).ι).obj
      ⟨twistingSheaf 𝒜 a, inferInstance⟩)
      (fun i ↦ (formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
        (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i)))
      ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
      (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F) := (rfl)

/-- The morphism defined by forms lies over the coefficient ring. -/
@[reassoc (attr := simp)]
theorem homOfForms_toSpecCoeff :
    homOfForms F ≫ toSpecCoeff ℬ = (formsDomain F).ι ≫ toSpecCoeff 𝒜 :=
  InvertibleSheaf.projectiveMap_appTop_toSpecCoeff _ _ _ _

/-- The morphism defined by forms pulls the coordinate open $`D_+(X_j)` back to $`D_+(F_j)`. -/
@[simp]
theorem homOfForms_preimage_basicOpen (j : I) :
    homOfForms F ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X j) =
      (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F j : MvPolynomial J R) := by
  refine (InvertibleSheaf.projectiveMap_preimage_basicOpen
    _ _ _ _ j).trans ?_
  exact (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top (M := twistingSheaf 𝒜 a) _ _).trans
    (congrArg _ (twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
      MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R J) a (F j)))

/-- *The morphism defined by forms in a chart*: on (an open of) $`D_+(F_i)`, {lean}`homOfForms F`
pulls the coordinate ratio $`X_j / X_i` back to $`F_j / F_i`. -/
theorem homOfForms_appLE_awayXRatio (i j : I) {V : (formsDomain F).toScheme.Opens}
    (hV : V ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) :
    (homOfForms F).appLE (basicOpen ℬ (MvPolynomial.X i)) V
        (hV.trans (homOfForms_preimage_basicOpen F i).ge)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      (formsDomain F).ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property 1 (F j) (by simp))) := by
  let M : (Proj 𝒜).Modules := twistingSheaf 𝒜 a
  let L : InvertibleSheaf (formsDomain F).toScheme :=
    (InvertibleSheaf.pullback (formsDomain F).ι).obj ⟨M, inferInstance⟩
  let s : I → Γ(L.obj, ⊤) := fun k ↦ (formsDomain F).ι.pullbackSectionsLE M ⊤ ⊤
    (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F k))
  have hN : V ≤ L.obj.nonvanishingLocus (s i) :=
    hV.trans (homOfForms_preimage_basicOpen F i).ge |>.trans
      (InvertibleSheaf.projectiveMap_preimage_basicOpen _ _ _ _ i).le
  -- Restricting the sections `Fₖ` to `V` is pulling back their restrictions to `D₊(Fᵢ)`.
  have hres (k : I) : L.obj.presheaf.map V.leTop.op (s k) =
      (formsDomain F).ι.pullbackSectionsLE M (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (toTwistingSheaf 𝒜 rfl (basicOpen 𝒜 (F i : MvPolynomial J R)) (F k)) := by
    rw [← res_toTwistingSheaf rfl (basicOpen 𝒜 (F i : MvPolynomial J R)).leTop,
      Scheme.Hom.pullbackSectionsLE_map]
    exact Scheme.Hom.presheaf_map_pullbackSectionsLE _ _ _ _ _ _ _
  have he : L.obj.nonvanishingLocus (s i) ≤ homOfForms F ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i) :=
    (InvertibleSheaf.projectiveMap_preimage_basicOpen _ _ _ _ i).ge
  rw [← Scheme.Hom.appLE_map _ he (homOfLE hN).op, CommRingCat.comp_apply]
  refine (congrArg ((formsDomain F).toScheme.presheaf.map (homOfLE hN).op)
    (L.projectiveMap_appLE_awayXRatio s
      ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
      (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F) i j)).trans
    ((L.eq_map_sectionRatio_iff s i j hN _).mpr ?_).symm
  rw [hres, hres, ← awayToSection_mk_smul_toTwistingSheaf rfl (F i) (F j), map_smulₛₗ]
  -- `map_smulₛₗ` writes the scalar with `CommRingCat.Hom.hom` rather than `ConcreteCategory.hom`.
  rfl

/-- Two morphisms to $`\mathbb{P}^I_R` agree if they agree over the coefficient ring and on every
coordinate ratio on a cover by opens mapping into the corresponding standard charts. -/
private theorem ext_of_appLE_awayXRatio {Z : Scheme.{u}} (f g : Z ⟶ Proj ℬ)
    (hbase : f ≫ toSpecCoeff ℬ = g ≫ toSpecCoeff ℬ)
    (V : I → Z.Opens) (hV : ⨆ i, V i = ⊤)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i))
    (hg : ∀ i, V i ≤ g ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i))
    (h : ∀ i j, f.appLE _ (V i) (hf i)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      g.appLE _ (V i) (hg i)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j))) :
    f = g :=
  Scheme.Hom.ext_of_appLE_away_generators f g hbase (fun i ↦ MvPolynomial.X i) (fun _ ↦ 1)
    (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule i) (fun _ ↦ one_pos) V hV hf hg
    (fun i ↦ Set.range (TauCeti.MvPolynomial.awayXRatio i))
    (fun i ↦ TauCeti.MvPolynomial.adjoin_range_awayXRatio i)
    (fun i ↦ Set.eqOn_range.mpr (funext (h i)))

/-- The coordinates $`X_i` define the inclusion of $`D_+(X) = \mathbb{P}^I_R` into
$`\mathbb{P}^I_R`. -/
@[simp]
theorem homOfForms_X :
    homOfForms (fun i : I ↦ (⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ :
      MvPolynomial.homogeneousSubmodule I R 1)) = (formsDomain _).ι := by
  refine ext_of_appLE_awayXRatio _ _ (by simp) _ ?_
    (fun i ↦ (homOfForms_preimage_basicOpen _ i).ge) (fun i ↦ le_rfl) fun i j ↦ ?_
  · exact iSup_formsDomain_ι_preimage_basicOpen_eq_top _
  · rw [homOfForms_appLE_awayXRatio _ i j le_rfl, TauCeti.MvPolynomial.awayXRatio_def]

section Comparison

variable {b : ℕ} (G : I → MvPolynomial.homogeneousSubmodule J R b)

/-- If $`F_i G_j = F_j G_i` for all $`i, j`, every point of $`D_+(F) \cap D_+(G)` lies in some
$`D_+(F_k) \cap D_+(G_k)`. -/
private theorem exists_mem_basicOpen_inf_basicOpen
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) {x : Proj 𝒜}
    (hx : x ∈ formsDomain F ⊓ formsDomain G) :
    ∃ k, x ∈ basicOpen 𝒜 (F k : MvPolynomial J R) ⊓ basicOpen 𝒜 (G k : MvPolynomial J R) := by
  obtain ⟨i, hi⟩ := (mem_formsDomain_iff F x).mp hx.1
  obtain ⟨k, hk⟩ := (mem_formsDomain_iff G x).mp hx.2
  have hik : (F i : MvPolynomial J R) * G k ∉ x.asHomogeneousIdeal :=
    fun h ↦ (x.isPrime.mem_or_mem h).elim hi hk
  rw [hFG] at hik
  exact ⟨k, fun h ↦ hik (Ideal.mul_mem_right _ _ h), hk⟩

/-- On an open $`W \subseteq D_+(F)`, the restriction of {lean}`homOfForms F` pulls $`X_j / X_i`
back to $`F_j / F_i` on (an open of) $`D_+(F_i)`. -/
private theorem homOfLE_homOfForms_appLE_awayXRatio {W : (Proj 𝒜).Opens}
    (hW : W ≤ formsDomain F) (i j : I) {V : W.toScheme.Opens}
    (hV : V ≤ W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R))
    (hV' : V ≤ ((Proj 𝒜).homOfLE hW ≫ homOfForms F) ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i)) :
    ((Proj 𝒜).homOfLE hW ≫ homOfForms F).appLE (basicOpen ℬ (MvPolynomial.X i)) V hV'
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      W.ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property 1 (F j) (by simp))) := by
  have hle : V ≤ (Proj 𝒜).homOfLE hW ⁻¹ᵁ
      ((formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) := by
    rwa [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (homOfForms_preimage_basicOpen F i).ge hle,
    CommRingCat.comp_apply, homOfForms_appLE_awayXRatio F i j le_rfl, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE]
  simp only [Scheme.homOfLE_ι]

/-- *Proportional forms define the same morphism*: if $`F_i G_j = F_j G_i` for all $`i, j`, the
morphisms defined by {lean}`F` and by {lean}`G` agree on $`D_+(F) \cap D_+(G)`. -/
theorem homOfLE_homOfForms_eq_homOfLE_homOfForms
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) :
    (Proj 𝒜).homOfLE (inf_le_left : formsDomain F ⊓ formsDomain G ≤ _) ≫ homOfForms F =
      (Proj 𝒜).homOfLE (inf_le_right : formsDomain F ⊓ formsDomain G ≤ _) ≫ homOfForms G := by
  let W := formsDomain F ⊓ formsDomain G
  let V (i : I) : W.toScheme.Opens :=
    W.ι ⁻¹ᵁ (basicOpen 𝒜 (F i : MvPolynomial J R) ⊓ basicOpen 𝒜 (G i : MvPolynomial J R))
  have hVF (i : I) : V i ≤ (Proj 𝒜).homOfLE (inf_le_left : W ≤ _) ⁻¹ᵁ
      ((formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) := by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    exact W.ι.preimage_mono inf_le_left
  have hVG (i : I) : V i ≤ (Proj 𝒜).homOfLE (inf_le_right : W ≤ _) ⁻¹ᵁ
      ((formsDomain G).ι ⁻¹ᵁ basicOpen 𝒜 (G i : MvPolynomial J R)) := by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    exact W.ι.preimage_mono inf_le_right
  refine ext_of_appLE_awayXRatio _ _ (by simp) V ?_
    (fun i ↦ (hVF i).trans (by rw [Scheme.Hom.comp_preimage, homOfForms_preimage_basicOpen]))
    (fun i ↦ (hVG i).trans (by rw [Scheme.Hom.comp_preimage, homOfForms_preimage_basicOpen]))
    fun i j ↦ ?_
  · refine eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    exact exists_mem_basicOpen_inf_basicOpen F G hFG x.property
  rw [homOfLE_homOfForms_appLE_awayXRatio F inf_le_left i j (W.ι.preimage_mono inf_le_left),
    homOfLE_homOfForms_appLE_awayXRatio G inf_le_right i j (W.ι.preimage_mono inf_le_right),
    ← Scheme.Hom.map_appLE W.ι le_rfl (homOfLE inf_le_left).op,
    ← Scheme.Hom.map_appLE W.ι le_rfl (homOfLE inf_le_right).op, CommRingCat.comp_apply,
    CommRingCat.comp_apply, map_awayToSection_mk_eq_map_awayToSection_mk _ _ 1 1 _ _ _ _
      (by rw [pow_one, pow_one, hFG, mul_comm])]

end Comparison

end Forms

section RationalMap

variable {a : ℕ} (F : I → MvPolynomial.homogeneousSubmodule J R a)

/-- If $`D_+(F)` is dense, the morphism $`D_+(F) \longrightarrow \mathbb{P}^I_R` defined by the
forms {lean}`F` is the rational map $`[F] : \mathbb{P}^J_R \dashrightarrow \mathbb{P}^I_R`. -/
def rationalMapOfForms (F : I → MvPolynomial.homogeneousSubmodule J R a)
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) : Proj 𝒜 ⤏ Proj ℬ :=
  Scheme.PartialMap.toRationalMap ⟨formsDomain F, hF, homOfForms F⟩

theorem rationalMapOfForms_def (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    rationalMapOfForms F hF =
      Scheme.PartialMap.toRationalMap ⟨formsDomain F, hF, homOfForms F⟩ := (rfl)

/-- The rational map $`[F]` is defined on $`D_+(F)`. -/
theorem formsDomain_le_domain_rationalMapOfForms (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    formsDomain F ≤ (rationalMapOfForms F hF).domain :=
  Scheme.PartialMap.le_domain_toRationalMap
    (⟨formsDomain F, hF, homOfForms F⟩ : Scheme.PartialMap _ _)

/-- *$`[F]` is {lean}`homOfForms F` on $`D_+(F)`*: when $`\mathbb{P}^J_R` is reduced, the canonical
representative of $`[F]` on its domain of definition, restricted to $`D_+(F)`, is
{lean}`homOfForms F`. -/
theorem rationalMapOfForms_toPartialMap_restrict_hom [IsReduced (Proj 𝒜)]
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    ((rationalMapOfForms F hF).toPartialMap.restrict (formsDomain F) hF
      (formsDomain_le_domain_rationalMapOfForms F hF)).hom = homOfForms F :=
  Scheme.PartialMap.toPartialMap_toRationalMap_restrict
    (⟨formsDomain F, hF, homOfForms F⟩ : Scheme.PartialMap _ _)

/-- The rational map $`[F]` lies over the coefficient ring. -/
instance isOver_rationalMapOfForms (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
  have : Scheme.PartialMap.IsOver ⟨formsDomain F, hF, homOfForms F⟩
      (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
    ⟨by simp only [over_polynomial, homOfForms_toSpecCoeff]⟩
  Scheme.RationalMap.isOver_toRationalMap _ _ _

section Comparison

variable {b : ℕ} (G : I → MvPolynomial.homogeneousSubmodule J R b)

/-- *Proportional forms define the same rational map*: if $`F_i G_j = F_j G_i` for all $`i, j`, then
$`[F] = [G]`. -/
theorem rationalMapOfForms_eq_of_mul_eq_mul (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    (hG : Dense (formsDomain G : Set (Proj 𝒜)))
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) :
    rationalMapOfForms F hF = rationalMapOfForms G hG :=
  Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨_, hF.inter_of_isOpen_left hG (formsDomain F).isOpen,
    inf_le_left, inf_le_right, homOfLE_homOfForms_eq_homOfLE_homOfForms F G hFG⟩

/-- *A common factor cancels*: $`[h F] = [F]` for a form {lean}`h`. -/
theorem rationalMapOfForms_mul (h : MvPolynomial.homogeneousSubmodule J R b)
    (hhF : Dense (formsDomain (fun i ↦
      (⟨h * F i, SetLike.mul_mem_graded h.property (F i).property⟩ :
        MvPolynomial.homogeneousSubmodule J R (b + a))) : Set (Proj 𝒜)))
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    rationalMapOfForms _ hhF = rationalMapOfForms F hF :=
  rationalMapOfForms_eq_of_mul_eq_mul _ _ hhF hF fun i j ↦ by ring

end Comparison

/-- *The coordinates define the identity*: $`[x_0 : \cdots : x_d] = id`. -/
@[simp]
theorem rationalMapOfForms_X
    (h : Dense (formsDomain (fun i : I ↦ (⟨MvPolynomial.X i,
      MvPolynomial.X_mem_homogeneousSubmodule i⟩ : MvPolynomial.homogeneousSubmodule I R 1)) :
        Set (Proj ℬ))) :
    rationalMapOfForms _ h = Scheme.RationalMap.id (Proj ℬ) := by
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ((Scheme.PartialMap.equiv_id_iff _).mpr ⟨_, h, le_rfl, ?_⟩)
  exact (Scheme.PartialMap.restrict_id_hom _).trans (homOfForms_X (R := R) (I := I))

end RationalMap

end AlgebraicGeometry.Proj
