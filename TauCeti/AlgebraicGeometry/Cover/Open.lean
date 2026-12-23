/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation
import scripts.DocRoles

set_option doc.verso true

/-!
# Open covers of schemes

A set $`s` generating the unit ideal of a commutative ring $`R` gives Mathlib's affine open cover
{name}`AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop` of $`\operatorname{Spec} R` by the
basic opens $`\operatorname{Spec} R[1/a]`, $`a \in s`. This file records the resulting
extensionality principle for morphisms out of $`\operatorname{Spec} R`, stated with the localization
maps $`R \to R[1/a]`. For a morphism from $`\operatorname{Spec} R` to any scheme, the elements whose
basic opens map into affine opens generate the unit ideal.

A morphism into a binary coproduct $`A \amalg B` factors through $`A` or through $`B` on the members
of an open cover of its source. Lifts along a jointly monic pair glue along an open cover. Morphisms
of $`S`-schemes, and of their base changes, are determined by their restrictions to an open cover of
$`S`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top`: two morphisms
  $`\operatorname{Spec} R \longrightarrow X` which agree after composing with every
  $`\operatorname{Spec} R[1/a] \longrightarrow \operatorname{Spec} R`, $`a \in s`, are equal.
* {forward}`AlgebraicGeometry.Scheme.Hom.span_basicOpen_range_subset_affine_eq_top`: the basic opens
  whose images under a morphism from $`\operatorname{Spec} R` lie in affine opens cover
  $`\operatorname{Spec} R`.
* {forward}`AlgebraicGeometry.Scheme.Hom.exists_openCover_coprod`: a morphism
  $`T \longrightarrow A \amalg B` factors through $`A` or through $`B` on each member of an open
  cover of $`T`.
* {forward}`AlgebraicGeometry.Scheme.Cover.isPullback_pullbackHom`: each member of the pullback
  cover forms a cartesian square with the corresponding member of the original cover.
* {forward}`AlgebraicGeometry.Scheme.OpenCover.exists_lift_of_jointlyMono₂`: for a jointly monic
  pair $`t, s : R \longrightarrow U`, a pair of morphisms $`T \longrightarrow U` lifts to $`R` once
  it lifts on an open cover of $`T`.
* {forward}`AlgebraicGeometry.Scheme.OpenCover.pullback₁_f_eq_counit_app_left`: the inclusions of
  the pulled-back open cover the pullback of $`\mathcal{U}` along the structure morphism of $`Y` are
  the counit components $`Y \times_S \mathcal{U}_i \longrightarrow Y`.
* {forward}`AlgebraicGeometry.Scheme.OpenCover.hom_ext_of_counit`: two $`S`-morphisms out of an
  $`S`-scheme $`Y` agree once they agree on the restrictions
  $`Y \times_S \mathcal{U}_i \longrightarrow Y` to an open cover $`\mathcal{U}` of $`S`.
* {forward}`AlgebraicGeometry.Scheme.OpenCover.pullback_hom_ext_of_counit`: the same for morphisms
  out of a base change $`Y \times_S \eta`, tested on the base changes of the restrictions of $`Y`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe v u

namespace AlgebraicGeometry.Scheme.Hom

/-- The elements whose basic opens map into affine opens generate the unit ideal. Thus they
give a cover via {name}`Scheme.affineOpenCoverOfSpanRangeEqTop` subordinate to affine opens of the
target. -/
theorem span_basicOpen_range_subset_affine_eq_top {A : Type u} [CommRing A]
    {X : Scheme.{u}} (g : Spec (.of A) ⟶ X) :
    Ideal.span {a : A | ∃ U : X.Opens, IsAffineOpen U ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g) ⊆ U} =
      ⊤ := by
  by_contra hs
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hs
  let p : Spec (.of A) := ⟨m, hm.isPrime⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g p)) isOpen_univ
  -- A basic open around `p` which the morphism `g` maps into `U`.
  obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := p) (u := g ⁻¹' U) hpU (U.is_open'.preimage g.continuous)
  have has : a ∈ {a : A | ∃ U : X.Opens, IsAffineOpen U ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g) ⊆ U} := by
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hsub
      ((PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le ⟨q, rfl⟩)
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hpa (hsm (Ideal.subset_span has))

/-- Every morphism {lean}`r : T ⟶ A ⨿ B` restricts, on the members of an open cover of {lean}`T`, to
a morphism through {lean}`A` or through {lean}`B`. -/
theorem exists_openCover_coprod {T A B : Scheme.{u}} (r : T ⟶ A ⨿ B) :
    ∃ 𝒰 : T.OpenCover.{u}, ∀ i, (∃ a, 𝒰.f i ≫ r = a ≫ coprod.inl) ∨
      ∃ b, 𝒰.f i ≫ r = b ≫ coprod.inr :=
  ⟨(coprodOpenCover.{u, u} A B).pullback₁ r, fun i ↦ by
    rcases i with ⟨⟩ | ⟨⟩
    · exact .inl ⟨pullback.snd _ _, pullback.condition⟩
    · exact .inr ⟨pullback.snd _ _, pullback.condition⟩⟩

end AlgebraicGeometry.Scheme.Hom

/-- Each member of the pullback of a cover along {lean}`f` is the fibre product along {lean}`f` of
the corresponding member of the original cover. -/
theorem AlgebraicGeometry.Scheme.Cover.isPullback_pullbackHom {X Y : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [IsJointlySurjectivePreserving P] (𝒰 : X.Cover.{v} (precoverage P)) (f : Y ⟶ X)
    (i : 𝒰.I₀) :
    IsPullback ((𝒰.pullback₁ f).f i) (𝒰.pullbackHom f i) f (𝒰.f i) := by
  -- The first projection is a component of the underlying hypercover, while the
  -- second is the scheme cover's map back to the original member.
  dsimp only [Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f, Scheme.Cover.pullbackHom]
  exact IsPullback.of_hasPullback _ _

namespace AlgebraicGeometry.Scheme.OpenCover

/-- A target-local property holds if it holds on explicit pullback models over a cover. -/
theorem of_forall_isPullback {X Y : Scheme.{u}} (𝒰 : Y.OpenCover.{v}) {f : X ⟶ Y}
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, ∃ (Z : Scheme.{u}) (a : Z ⟶ X) (b : Z ⟶ 𝒰.X i),
      IsPullback a b f (𝒰.f i) ∧ P b) : P f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒰]
  intro i
  obtain ⟨Z, a, b, H, hb⟩ := h i
  simp only [Scheme.Cover.pullbackHom]
  apply (MorphismProperty.cancel_left_of_respectsIso (P := P) H.isoPullback.hom _).mp
  exact H.isoPullback_hom_snd.symm ▸ hb

/-- For a jointly monic pair $`t, s : R \longrightarrow U`, the pair $`(a, c)` of morphisms
$`T \longrightarrow U` lifts to {lean}`R` as soon as it does on the members of an open cover of
{lean}`T`. -/
theorem exists_lift_of_jointlyMono₂ {T R U : Scheme.{u}} {t s : R ⟶ U} [JointlyMono₂ t s]
    {a c : T ⟶ U} (𝒰 : T.OpenCover.{u})
    (h : ∀ i, ∃ r : 𝒰.X i ⟶ R, r ≫ t = 𝒰.f i ≫ a ∧ r ≫ s = 𝒰.f i ≫ c) :
    ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = c := by
  choose r ht hs using h
  have hr : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ r i = pullback.snd _ _ ≫ r j := fun i j ↦
    JointlyMono₂.right_cancellation (p₁ := t) (p₂ := s) _ _
      (by simp [ht, pullback.condition_assoc])
      (by simp [hs, pullback.condition_assoc])
  exact ⟨𝒰.glueMorphisms r hr, 𝒰.hom_ext _ _ fun i ↦ by simp [ht],
    𝒰.hom_ext _ _ fun i ↦ by simp [hs]⟩

/-- The {lean}`i`-th inclusion $`Y \times_S \mathcal{U}_i \longrightarrow Y` of the open cover of an
{lean}`S`-scheme {lean}`Y` pulled back from an open cover {lean}`𝒰` of {lean}`S` is the underlying
morphism of the counit of {lean}`Over.map (𝒰.f i) ⊣ Over.pullback (𝒰.f i)` at {lean}`Y`. -/
theorem pullback₁_f_eq_counit_app_left {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) (Y : Over S)
    (i : 𝒰.I₀) :
    (𝒰.pullback₁ Y.hom).f i = ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y).left :=
  rfl

/-- Two {lean}`S`-morphisms out of an {lean}`S`-scheme {lean}`Y` agree once they agree on the
restrictions $`Y \times_S \mathcal{U}_i \longrightarrow Y` of {lean}`Y` to the members of an open
cover {lean}`𝒰` of {lean}`S`.
-/
theorem hom_ext_of_counit {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) {Y T : Over S} {f₁ f₂ : Y ⟶ T}
    (h : ∀ i, (Over.mapPullbackAdj (𝒰.f i)).counit.app Y ≫ f₁ =
      (Over.mapPullbackAdj (𝒰.f i)).counit.app Y ≫ f₂) : f₁ = f₂ := by
  ext1
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ Y.hom) _ _ fun (i : 𝒰.I₀) ↦ ?_
  rw [pullback₁_f_eq_counit_app_left]
  exact congr($(h i).left)

/-- Two {lean}`η`-morphisms out of the base change $`Y \times_S \eta` of an {lean}`S`-scheme
{lean}`Y` along $`j : \eta \longrightarrow S` agree once they agree on the base changes along
{lean}`j` of the restrictions of {lean}`Y` to the members of an open cover {lean}`𝒰` of {lean}`S`.
-/
theorem pullback_hom_ext_of_counit {η S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) (j : η ⟶ S)
    {Y : Over S} {T : Over η} {φ₁ φ₂ : (Over.pullback j).obj Y ⟶ T}
    (h : ∀ i, (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ₁ =
      (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ₂) : φ₁ = φ₂ := by
  ext1
  refine Scheme.Cover.hom_ext ((𝒰.pullback₁ Y.hom).pullback₁ (pullback.fst Y.hom j)) _ _
    fun (i : 𝒰.I₀) ↦ ?_
  -- As in `hom_ext_of_counit`, the `i`-th member of the doubly pulled back cover is restated by
  -- its definition, since rewriting the cover would also change the type of the index `i`.
  change pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) ≫ φ₁.left =
      pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) ≫ φ₂.left
  -- The `i`-th member of the cover factors through the base change of the `i`-th restriction
  -- of `Y`.
  obtain ⟨m, hm⟩ : ∃ m, m ≫
      ((Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y)).left =
        pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) :=
    ⟨(pullbackSymmetry _ _).hom ≫ (pullbackRightPullbackFstIso Y.hom j _).hom ≫
      (pullback.congrHom pullback.condition rfl).hom, by
        apply pullback.hom_ext <;> simp [pullback.condition]⟩
  rw [← hm, Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, h i]

end AlgebraicGeometry.Scheme.OpenCover

namespace TauCeti.AlgebraicGeometry.Spec

/-- Two morphisms out of $`\operatorname{Spec} R` agree once they agree on the basic opens
$`\operatorname{Spec} R[1/a]`, $`a \in s`, for a set {lean}`s` generating the unit ideal of
{lean}`R`. -/
theorem hom_ext_of_span_eq_top {R : Type u} [CommRing R] (s : Set R) (hs : Ideal.span s = ⊤)
    {X : Scheme.{u}} {f g : Spec (.of R) ⟶ X}
    (h : ∀ a : s, Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.val))) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.val))) ≫ g) : f = g :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) (fun a : s ↦ a.val)
    (by rwa [Subtype.range_coe])).openCover.hom_ext _ _ h

end TauCeti.AlgebraicGeometry.Spec
