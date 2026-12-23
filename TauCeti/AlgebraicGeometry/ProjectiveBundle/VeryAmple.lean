/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Relatively very ample invertible sheaves

Let $`f : X \longrightarrow S` be a morphism of schemes. An invertible sheaf $`L` on $`X` is
*relatively very ample* for $`f` if there are a quasi-coherent module $`E` on $`S` and an immersion
$`i : X \longrightarrow P(E) = \operatorname{Proj}_S(\operatorname{Sym} E)` over $`S` with
$`i^* \mathcal{O}(1) \cong L`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple)}`ProjectiveBundles.IsRelativelyVeryAmple`).
Immersions need not be closed, so $`X` need not be proper over $`S`. This is the notion of relative
very ampleness through which projective embeddings of moduli problems are constructed.

The twisting sheaf $`\mathcal{O}(1)` of every projective bundle is relatively very ample for its
projection, witnessed by the identity
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one)}`projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one`).
Relative very ampleness passes to immersions into $`X`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple.pullback)}`IsRelativelyVeryAmple.pullback`)
and is stable under arbitrary base change
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple.of_isPullback)}`IsRelativelyVeryAmple.of_isPullback`):
if $`X'` is the base change of $`X` along $`g : S' \longrightarrow S`, then $`X'` is also the base
change of $`X \longrightarrow P(E)` along $`P(g^* E) \longrightarrow P(E)`, because $`P(g^* E)` is
the base change of $`P(E)` along $`g`, and that morphism pulls $`\mathcal{O}(1)` back to
$`\mathcal{O}(1)`.

Since the projection $`P(E) \longrightarrow S` is separated
({name (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isSeparated_projection)}`projectiveBundle.isSeparated_projection`),
an immersion $`X \longrightarrow P(E)` over $`S` is universally closed, hence a closed immersion, as
soon as $`X` is universally closed over $`S`, for instance proper. Hence a relatively very ample
sheaf for a universally closed morphism is witnessed by a closed immersion
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple.exists_isClosedImmersion)}`IsRelativelyVeryAmple.exists_isClosedImmersion`).

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple f L`: the
  invertible sheaf $`L` on $`X` is relatively very ample for $`f : X \longrightarrow S`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one)}`projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one`:
  $`\mathcal{O}(1)` on $`P(E)` is relatively very ample for the projection
  $`P(E) \longrightarrow S`.
* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple.of_isPullback)}`IsRelativelyVeryAmple.of_isPullback`:
  relative very ampleness is stable under base change.
* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple.exists_isClosedImmersion)}`IsRelativelyVeryAmple.exists_isClosedImmersion`:
  for a universally closed morphism, relative very ampleness is witnessed by a closed immersion.

## References

* [The Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM), for the definition
  of a relatively very ample invertible sheaf.
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §4.4.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles

open _root_.AlgebraicGeometry

/-- An invertible sheaf {lean}`L` on {lean}`X` is *relatively very ample* for
$`f : X \longrightarrow S` if there are a quasi-coherent module $`E` on {lean}`S` and an immersion
$`i : X \longrightarrow P(E)` over {lean}`S` such that {lean}`L` is isomorphic to the pullback
$`i^* \mathcal{O}(1)` of the twisting sheaf of the projective bundle $`P(E)`. -/
@[stacks 01VM]
def IsRelativelyVeryAmple {S X : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
    IsImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
      Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅ L.obj)

variable {S X : Scheme.{u}} {f : X ⟶ S} {L : InvertibleSheaf X}

/-- Unfolding of {name}`IsRelativelyVeryAmple`: {lean}`L` is relatively very ample for {lean}`f`
exactly when it is the pullback of $`\mathcal{O}(1)` along an immersion of {lean}`X` over {lean}`S`
into some projective bundle $`P(E)`. -/
theorem isRelativelyVeryAmple_iff :
    IsRelativelyVeryAmple f L ↔
      ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
        IsImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
          Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅
            L.obj) :=
  Iff.rfl

/-- An immersion $`i : X \longrightarrow P(E)` over {lean}`S` together with an isomorphism
$`i^* \mathcal{O}(1) \cong L` witnesses that {lean}`L` is relatively very ample. -/
theorem IsRelativelyVeryAmple.of_isImmersion {E : S.Modules} [E.IsQuasicoherent]
    (i : X ⟶ projectiveBundle S E) [IsImmersion i] (hi : i ≫ projectiveBundle.projection S E = f)
    (e : (Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅ L.obj) :
    IsRelativelyVeryAmple f L :=
  ⟨E, inferInstance, i, inferInstance, hi, ⟨e⟩⟩

/-- Relative very ampleness only depends on the isomorphism class of the invertible sheaf. -/
theorem IsRelativelyVeryAmple.of_iso (h : IsRelativelyVeryAmple f L) {L' : InvertibleSheaf X}
    (e : L.obj ≅ L'.obj) : IsRelativelyVeryAmple f L' := by
  obtain ⟨E, _, i, _, hi, ⟨e'⟩⟩ := h
  exact .of_isImmersion i hi (e' ≪≫ e)

/-- *The twisting sheaf $`\mathcal{O}(1)` of a projective bundle is relatively very ample* for the
projection $`P(E) \longrightarrow S`, witnessed by the identity of $`P(E)`. -/
theorem projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one (S : Scheme.{u})
    (E : S.Modules) [E.IsQuasicoherent] :
    IsRelativelyVeryAmple (projectiveBundle.projection S E)
      (projectiveBundle.twistingSheaf S E 1) :=
  .of_isImmersion (𝟙 _) (Category.id_comp _) ((Scheme.Modules.pullbackId _).app _)

/-- *Relative very ampleness passes to immersions.* If {lean}`L` is relatively very ample for
$`f : X \longrightarrow S` and $`j : Y \longrightarrow X` is an immersion, then $`j^* L` is
relatively very ample for $`j \gg f`. -/
theorem IsRelativelyVeryAmple.pullback (h : IsRelativelyVeryAmple f L) {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsImmersion j] :
    IsRelativelyVeryAmple (j ≫ f) ((InvertibleSheaf.pullback j).obj L) := by
  obtain ⟨E, _, i, _, rfl, ⟨e⟩⟩ := h
  exact .of_isImmersion (j ≫ i) (Category.assoc _ _ _)
    (((Scheme.Modules.pullbackComp j i).app _).symm ≪≫ (Scheme.Modules.pullback j).mapIso e)

/-- *Relative very ampleness is stable under base change.* Given a pullback square of schemes with
$`f' : X' \longrightarrow S'` the base change of $`f : X \longrightarrow S` along
$`g : S' \longrightarrow S` and $`g' : X' \longrightarrow X` the projection, if {lean}`L` is
relatively very ample for {lean}`f`, then its pullback along {lean}`g'` is relatively very ample for
{lean}`f'`. The witnessing immersion into $`P(g^* E)` is the base change of the immersion
$`X \longrightarrow P(E)` along $`P(g^* E) \longrightarrow P(E)`. -/
theorem IsRelativelyVeryAmple.of_isPullback {X' S' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) (h : IsRelativelyVeryAmple f L) :
    IsRelativelyVeryAmple f' ((InvertibleSheaf.pullback g').obj L) := by
  obtain ⟨E, hE, i, _, hi, ⟨e⟩⟩ := h
  let F : QuasicoherentSheaf S := ⟨E, hE⟩
  have hP := projectiveBundle.isPullback g F
  -- The morphism `X' ⟶ P(g^* E)` induced by `f'` and `g' ≫ i`.
  let i' : X' ⟶ projectiveBundle S' ((QuasicoherentSheaf.pullback g).obj F).obj :=
    hP.lift f' (g' ≫ i) (by rw [Category.assoc, hi, H.w])
  have hi'₁ : i' ≫ projectiveBundle.projection S' _ = f' := hP.lift_fst _ _ _
  have hi'₂ : i' ≫ projectiveBundle.pullbackHom g F = g' ≫ i := hP.lift_snd _ _ _
  -- The square formed by `i'`, `i` and `P(g^* E) ⟶ P(E)` is cartesian, since pasting it with the
  -- cartesian square of `P(g^* E)` gives the cartesian square of `X'`.
  have hA : IsPullback i' g' (projectiveBundle.pullbackHom g F) i :=
    IsPullback.of_right (by rw [hi'₁, hi]; exact H.flip) hi'₂ hP
  have : IsImmersion i' := MorphismProperty.of_isPullback hA.flip ‹IsImmersion i›
  exact .of_isImmersion i' hi'₁
    ((Scheme.Modules.pullback i').mapIso
        (projectiveBundle.pullbackHomTwistingSheafIso g F 1).symm ≪≫
      (Scheme.Modules.pullbackComp i' _).app _ ≪≫ (Scheme.Modules.pullbackCongr hi'₂).app _ ≪≫
      ((Scheme.Modules.pullbackComp g' i).app _).symm ≪≫ (Scheme.Modules.pullback g').mapIso e)

/-- *For a universally closed morphism, relative very ampleness is witnessed by a closed immersion.*
If {lean}`L` is relatively very ample for a universally closed $`f : X \longrightarrow S`, for
instance a proper one, then {lean}`L` is the pullback of $`\mathcal{O}(1)` along a closed immersion
of {lean}`X` over {lean}`S` into a projective bundle. -/
theorem IsRelativelyVeryAmple.exists_isClosedImmersion [UniversallyClosed f]
    (h : IsRelativelyVeryAmple f L) :
    ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
      IsClosedImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
        Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅
          L.obj) := by
  obtain ⟨E, _, i, _, rfl, he⟩ := h
  have : UniversallyClosed i := .of_comp_of_isSeparated i (projectiveBundle.projection S E)
  exact ⟨E, inferInstance, i, .of_isPreimmersion i i.isClosedMap.isClosed_range, rfl, he⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles
