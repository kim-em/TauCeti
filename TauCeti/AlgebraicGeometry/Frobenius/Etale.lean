/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Frobenius of an étale morphism is an isomorphism

Let $`p` be a prime, $`S` a scheme in which $`p` vanishes and $`\pi : X \longrightarrow S` a
morphism. The relative Frobenius $`F_{X/S} : X \longrightarrow X^{(p)} = X \times_{S, F_S} S` is
always a universal homeomorphism, but in general not an isomorphism: for the affine line it is
$`t \mapsto t^p`. When $`\pi` is étale, it is an isomorphism, with no hypothesis on $`S`; in
particular $`F_S` itself need not be an isomorphism. Equivalently, the square formed by the absolute
Frobenii of $`X` and $`S` and two copies of $`\pi` is cartesian. The same holds for the iterated
relative Frobenius $`F^n_{X/S}`.

The relative Frobenius of an étale morphism is a morphism between schemes étale over $`S`, so it is
étale, and it is universally injective and surjective as a universal homeomorphism; an étale
universally injective surjective morphism is an isomorphism.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_iterateRelativeFrobenius_iff_isPullback` and
  {forward}`AlgebraicGeometry.Scheme.Hom.isIso_relativeFrobenius_iff_isPullback`: the (iterated)
  relative Frobenius of $`\pi` is an isomorphism exactly when the square of absolute Frobenii over
  $`\pi` is cartesian.
* Instances: for $`\pi` étale, the relative Frobenius and its iterates are étale and isomorphisms.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_iterateFrobenius_of_etale` and
  {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_frobenius_of_etale`: for $`\pi` étale, the
  square of (iterated) absolute Frobenii over $`\pi` is cartesian.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_relativeFrobenius_of_etale`: for an étale
  morphism $`g : X \longrightarrow Y` over $`S`, the relative Frobenius of $`X` is the base change
  of that of $`Y` along $`g^{(p)} : X^{(p)} \longrightarrow Y^{(p)}`. This reduces properties of the
  relative Frobenius of a scheme étale over affine space to the affine space itself.
* {forward}`AlgebraicGeometry.Scheme.Hom.of_openCover_relativeFrobenius`: a property local on the
  target holds for the relative Frobenius of $`X` once it holds for that of each member of an open
  cover.

## References

* The Stacks Project, [Tag 0EBS](https://stacks.math.columbia.edu/tag/0EBS): the relative
  Frobenius of an étale morphism is an isomorphism.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (π : X ⟶ S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The iterated relative Frobenius $`F^n_{X/S}` of {lean}`π` is an isomorphism exactly when the
square formed by the {lean}`n`-fold absolute Frobenii $`F_X^n` and $`F_S^n` and two copies of
{lean}`π` is cartesian. -/
theorem isIso_iterateRelativeFrobenius_iff_isPullback (n : ℕ) :
    IsIso (π.iterateRelativeFrobenius p hS n) ↔
      IsPullback (X.iterateFrobenius p (natCast_eq_zero_of_hom π hS) n) π π
        (S.iterateFrobenius p hS n) := by
  have hsq : CommSq (X.iterateFrobenius p (natCast_eq_zero_of_hom π hS) n) π π
      (S.iterateFrobenius p hS n) := ⟨iterateFrobenius_naturality _ hS π n⟩
  refine ⟨fun _ ↦ .of_iso_pullback hsq (asIso (π.iterateRelativeFrobenius p hS n)) (by simp)
    (by simp), fun h ↦ ?_⟩
  -- the comparison isomorphism of `h` with the Frobenius twist is the iterated relative Frobenius
  convert (h.isoPullback.isIso_hom : IsIso h.isoPullback.hom)
  ext <;> simp

/-- The relative Frobenius $`F_{X/S}` of {lean}`π` is an isomorphism exactly when the square formed
by the absolute Frobenii $`F_X` and $`F_S` and two copies of {lean}`π` is cartesian. -/
theorem isIso_relativeFrobenius_iff_isPullback :
    IsIso (π.relativeFrobenius p hS) ↔
      IsPullback (X.frobenius p (natCast_eq_zero_of_hom π hS)) π π (S.frobenius p hS) := by
  have hsq : CommSq (X.frobenius p (natCast_eq_zero_of_hom π hS)) π π (S.frobenius p hS) :=
    ⟨frobenius_naturality _ hS π⟩
  refine ⟨fun _ ↦ .of_iso_pullback hsq (asIso (π.relativeFrobenius p hS)) (by simp) (by simp),
    fun h ↦ ?_⟩
  -- the comparison isomorphism of `h` with the Frobenius twist is the relative Frobenius
  convert (h.isoPullback.isIso_hom : IsIso h.isoPullback.hom)
  ext <;> simp

variable [Etale π]

/-- The iterated relative Frobenius of an étale morphism is étale. -/
instance etale_iterateRelativeFrobenius (n : ℕ) : Etale (π.iterateRelativeFrobenius p hS n) :=
  -- its composite with the étale projection `X^{(p^n)} ⟶ S` is the étale morphism `π`
  have : Etale (π.iterateRelativeFrobenius p hS n ≫ pullback.snd _ _) := by
    rw [iterateRelativeFrobenius_snd]; infer_instance
  Etale.of_comp _ (pullback.snd _ _)

/-- The relative Frobenius of an étale morphism is étale. -/
instance etale_relativeFrobenius : Etale (π.relativeFrobenius p hS) :=
  -- its composite with the étale projection `X^{(p)} ⟶ S` is the étale morphism `π`
  have : Etale (π.relativeFrobenius p hS ≫ pullback.snd _ _) := by
    rw [relativeFrobenius_snd]; infer_instance
  Etale.of_comp _ (pullback.snd _ _)

/-- *The iterated relative Frobenius of an étale morphism is an isomorphism.* -/
instance isIso_iterateRelativeFrobenius (n : ℕ) : IsIso (π.iterateRelativeFrobenius p hS n) :=
  isIso_of_etale_of_universallyInjective_of_surjective _

/-- *The relative Frobenius of an étale morphism is an isomorphism.* Stacks, Tag 0EBS. -/
instance isIso_relativeFrobenius : IsIso (π.relativeFrobenius p hS) :=
  isIso_of_etale_of_universallyInjective_of_surjective _

/-- For $`\pi : X \longrightarrow S` étale, the square formed by the {lean}`n`-fold absolute
Frobenii $`F_X^n` and $`F_S^n` and two copies of {lean}`π` is cartesian. -/
theorem isPullback_iterateFrobenius_of_etale (n : ℕ) :
    IsPullback (X.iterateFrobenius p (natCast_eq_zero_of_hom π hS) n) π π
      (S.iterateFrobenius p hS n) :=
  (π.isIso_iterateRelativeFrobenius_iff_isPullback p hS n).1 inferInstance

/-- For $`\pi : X \longrightarrow S` étale, the square formed by the absolute Frobenii $`F_X` and
$`F_S` and two copies of {lean}`π` is cartesian. -/
theorem isPullback_frobenius_of_etale :
    IsPullback (X.frobenius p (natCast_eq_zero_of_hom π hS)) π π (S.frobenius p hS) :=
  (π.isIso_relativeFrobenius_iff_isPullback p hS).1 inferInstance

omit [Etale π]

variable {Y : Scheme.{u}} {π p}

/-- *The relative Frobenius is compatible with étale morphisms.* For an étale morphism
$`g : X \longrightarrow Y` of schemes over {lean}`S`, the relative Frobenius of {lean}`X` is the
base change of the relative Frobenius of {lean}`Y` along the morphism
$`X^{(p)} \longrightarrow Y^{(p)}` induced by {lean}`g`. -/
theorem isPullback_relativeFrobenius_of_etale (πY : Y ⟶ S) (g : X ⟶ Y) [Etale g]
    (hg : g ≫ πY = π) :
    IsPullback (π.relativeFrobenius p hS) g
      (pullback.map π _ πY _ g (𝟙 S) (𝟙 S) (by simp [hg]) (by simp))
      (πY.relativeFrobenius p hS) := by
  -- the projections `X^{(p)} ⟶ X` and `Y^{(p)} ⟶ Y` form a cartesian square over `g`
  have hfst : IsPullback (pullback.fst π (S.frobenius p hS))
      (pullback.map π _ πY _ g (𝟙 S) (𝟙 S) (by simp [hg]) (by simp)) g
      (pullback.fst πY (S.frobenius p hS)) := by
    refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback πY (S.frobenius p hS))
    simpa [hg] using IsPullback.of_hasPullback π (S.frobenius p hS)
  -- composed with it, the square is the cartesian square of absolute Frobenii over `g`
  refine IsPullback.of_right ?_ (relativeFrobenius_naturality hS πY g hg) hfst
  simpa using isPullback_frobenius_of_etale g p (natCast_eq_zero_of_hom πY hS)

variable (π) in
/-- A property of morphisms that is local on the target holds for the relative Frobenius of
{lean}`X` once it holds for the relative Frobenius of every member of an open cover {lean}`𝒰` of
{lean}`X`: the Frobenius twists of the members of {lean}`𝒰` cover $`X^{(p)}`, and over the twist of
$`\mathcal{U}_i` the relative Frobenius of {lean}`X` is that of $`\mathcal{U}_i`. -/
theorem of_openCover_relativeFrobenius (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] (𝒰 : X.OpenCover)
    (H : ∀ i, P ((𝒰.f i ≫ π).relativeFrobenius p hS)) : P (π.relativeFrobenius p hS) := by
  have key (i : 𝒰.I₀) : P (pullback.snd (π.relativeFrobenius p hS)
      (pullback.map (𝒰.f i ≫ π) (S.frobenius p hS) π (S.frobenius p hS) (𝒰.f i) (𝟙 S) (𝟙 S)
        (by simp) (by simp))) := by
    have h := (isPullback_relativeFrobenius_of_etale hS π (𝒰.f i) rfl).flip
    rw [← h.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
    exact H i
  exact IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeft 𝒰 π (S.frobenius p hS)) fun i ↦ key i

end AlgebraicGeometry.Scheme.Hom
