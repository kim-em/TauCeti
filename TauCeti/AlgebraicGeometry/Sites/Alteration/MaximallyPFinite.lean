/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyPFinite
public import TauCeti.AlgebraicGeometry.Sites.Alteration.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximally $`P`-finite morphisms of alterations

Every morphism of alt/S has finite residue field extensions at the component-generic points of its
source, so in alt/S a morphism $`f : X \longrightarrow Y` is maximally $`P`-finite
({name}`AlgebraicGeometry.Scheme.Hom.IsMaximallyPFinite`) exactly when every component-generic point
of $`Y` in its image is the image of a component-generic point of $`X` of $`P`-number generic
degree.

When $`P` contains no prime, or every prime but at most one, as for
$`\mathcal{l}' = \{\mathcal{l}\}^{c}` with $`\mathcal{l}` prime and for the degenerate values
$`\mathcal{l} = 1` and $`\mathcal{l} = \infty`, maximal $`P`-finiteness is stable under base change
in alt/S. The fibre product $`(X \times_Z Y)^{\mathrm{md}}` of alt/S keeps only the closure of the
generic fibre of the ordinary fibre product, but this contains every point over a component-generic
point of $`S`. These points include the points of $`P`-number degree supplied by
{name}`AlgebraicGeometry.Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd`, and they are
component-generic points of $`(X \times_Z Y)^{\mathrm{md}}` because it is finite over the generic
points of $`S`. Base change of the generating proper surjective coverings is what the topology of
$`\mathcal{l}'`-alterations on alt/S is built from.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_iff`: maximal $`P`-finiteness of a
  morphism of alt/S is the existence of points of $`P`-number degree.
* {forward}`AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_pullbackSnd`: the base change
  $`(X \times_Z Y)^{\mathrm{md}} \longrightarrow Y` of a maximally $`P`-finite morphism
  $`X \longrightarrow Z` is maximally $`P`-finite.
* {forward}`AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_of_isPullback`: the same for any fibre
  product square of alt/S.

## References

* F. Orgogozo, _Topologies adaptées à l'uniformisation locale_, Exposé II, Lemma 1.2.7, in
  _Travaux de Gabber_, Astérisque *363–364* (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits Set TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Alt

variable {S : Scheme.{u}} {P : Set ℕ}

/-- The residue field extensions of a morphism of alt/S at the component-generic points of its
source are finite. -/
theorem residueDegree_pos {X Y : S.Alt} (f : X ⟶ Y) {x : X.left}
    (hx : x ∈ genericPoints X.left) : 0 < f.hom.left.residueDegree x :=
  (hom_isFiniteOverGenericPoints f).residueDegree_pos
    (f.hom.left.isMaximallyDominating_iff.mp (hom_isMaximallyDominating f) x hx)

/-- A morphism of alt/S is maximally {lean}`P`-finite exactly when every component-generic point of
its target in its image is the image of a component-generic point of {lean}`P`-number generic
degree. -/
theorem isMaximallyPFinite_iff {X Y : S.Alt} (f : X ⟶ Y) :
    f.hom.left.IsMaximallyPFinite P ↔ ∀ y ∈ genericPoints Y.left, y ∈ range f.hom.left →
      ∃ x ∈ genericPoints X.left, f.hom.left x = y ∧ IsPNumber P (f.hom.left.residueDegree x) :=
  ⟨fun h ↦ h.exists_isPNumber_residueDegree, fun h ↦ ⟨fun _ hx ↦ residueDegree_pos f hx, h⟩⟩

variable [IsLocallyNoetherian S] {X Y Z : S.Alt} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- *Base change in alt/S.* Suppose that {lean}`P` contains no prime, or every prime but at most
one. If $`f : X \longrightarrow Z` is a maximally {lean}`P`-finite morphism of alt/S, then so is its
base change $`(X \times_Z Y)^{\mathrm{md}} \longrightarrow Y` along any $`g : Y \longrightarrow Z`.
-/
theorem isMaximallyPFinite_pullbackSnd
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hf : f.hom.left.IsMaximallyPFinite P) : (pullbackSnd f g).hom.left.IsMaximallyPFinite P := by
  rw [isMaximallyPFinite_iff]
  rintro _ hy ⟨p, rfl⟩
  simp only [pullbackSnd_hom_left, Scheme.Hom.comp_apply] at hy ⊢
  -- The image `z` of `y` in `Z` is component-generic and lies in the image of `f`.
  have hz := g.hom.left.isMaximallyDominating_iff.mp (hom_isMaximallyDominating g) _ hy
  obtain ⟨x, hx, hfx, hdx⟩ := hf.exists_isPNumber_residueDegree _ hz
    ⟨_, by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩
  -- Some point `t` of `X ×_Z Y` over `x` and `y` has `P`-number degree over `y`.
  obtain ⟨t, ht₁, ht₂, hdt⟩ := Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd hfx hP hdx
  -- It lies over the component-generic point `X.hom x` of `S`, hence in `(X ×_Z Y)^md`, where
  -- it is component-generic since `(X ×_Z Y)^md` is finite over the generic points of `S`.
  have hxS : (pullback.fst _ _ ≫ X.hom) t ∈ genericPoints S := by
    rw [Scheme.Hom.comp_apply, ht₁]
    exact X.hom.isMaximallyDominating_iff.mp X.isMaximallyDominating x hx
  obtain ⟨p', rfl⟩ : t ∈ range (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι := by
    rw [Scheme.Hom.range_dominantPartι]
    exact subset_closure hxS
  refine ⟨p', (pullbackObj f g).isFiniteOverGenericPoints.mem_genericPoints ?_, by simp [ht₂], ?_⟩
  · simpa [← Scheme.Hom.dominantPartι_comp] using hxS
  · simpa using hdt

variable {f g} in
/-- *Fibre product squares in alt/S.* Suppose that {lean}`P` contains no prime, or every prime but
at most one. In a fibre product square of alt/S, the side parallel to a maximally {lean}`P`-finite
morphism is maximally {lean}`P`-finite. -/
theorem isMaximallyPFinite_of_isPullback {W : S.Alt} {fst : W ⟶ X} {snd : W ⟶ Y}
    (h : IsPullback fst snd f g)
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hf : f.hom.left.IsMaximallyPFinite P) : snd.hom.left.IsMaximallyPFinite P := by
  let e := h.isoIsPullback _ _ (isPullback f g)
  have : IsIso e.hom.hom.left := ((forget S ⋙ Over.forget S).mapIso e).isIso_hom
  rw [← h.isoIsPullback_hom_snd _ _ (isPullback f g)]
  exact (isMaximallyPFinite_pullbackSnd f g hP hf).comp
    (Scheme.Hom.isMaximallyPFinite_of_isIso _ P)
    (Scheme.Hom.isMaximallyDominating_of_isOpenImmersion _)
    (fun y _ ↦ e.hom.hom.left.surjective y)

end AlgebraicGeometry.Scheme.Alt
