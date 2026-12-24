/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the second factor of a pullback, and sections

Fix $`\pi : Y \longrightarrow S`. A morphism $`k : T' \longrightarrow T` with $`k \gg a = a'`
induces the base-change morphism

$$`\operatorname{pullback.mapSnd}(\pi, a, a', k, hk) : \operatorname{pullback}(\pi, a') \longrightarrow \operatorname{pullback}(\pi, a)`

which is the identity on the first factor $`Y` and $`k` on the second. A lift
$`s : T \longrightarrow Y` of $`a : T \longrightarrow S` through $`\pi` induces a section
$`\operatorname{pullbackSection}(\pi, a, s, hs) : T \longrightarrow \operatorname{pullback}(\pi, a)`
of the second projection $`\operatorname{pullback.snd}(\pi, a)`, with first projection $`s`.

When $`s = a \gg \sigma` for a section $`\sigma` of $`\pi`,
$`\operatorname{pullbackSection}(\pi, a, s, hs)` is the section underlying
{name (scope := "TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi")}`CategoryTheory.SplitEpi.pullback`.

## Main definitions

* {forward}`CategoryTheory.Limits.pullback.mapSnd`: the morphism
  $`\operatorname{pullback}(\pi, a') \longrightarrow \operatorname{pullback}(\pi, a)` induced by a
  morphism $`k : T' \longrightarrow T` over $`S`.
* {forward}`CategoryTheory.Limits.pullbackSection`: the section of
  $`\operatorname{pullback.snd}(\pi, a)` induced by a lift of $`a` through $`\pi`.

## Main results

* {forward}`CategoryTheory.Limits.pullback.mapSnd_id` and
  {forward}`CategoryTheory.Limits.pullback.mapSnd_comp`:
  {forward (full := CategoryTheory.Limits.pullback.mapSnd)}`pullback.mapSnd` preserves identities
  and composition.
* {forward}`CategoryTheory.Limits.pullback.isKernelPair_mapSnd`: base change of the second factor
  along a kernel pair of $`p : T \longrightarrow S` is a kernel pair of
  $`\operatorname{pullback.fst}(\pi, p) : Y \times_S T \longrightarrow Y`.
* {forward}`CategoryTheory.IsKernelPair.of_isPullback`: the kernel pair of a base change is the base
  change of the kernel pair, for arbitrary pullback squares.
* {forward}`CategoryTheory.Limits.pullbackSection_comp_mapSnd`:
  {forward (full := CategoryTheory.Limits.pullbackSection)}`pullbackSection` is natural across
  {forward (full := CategoryTheory.Limits.pullback.mapSnd)}`pullback.mapSnd`.

## Provenance

{forward (full := CategoryTheory.Limits.pullback.mapSnd)}`pullback.mapSnd`,
{forward (full := CategoryTheory.Limits.pullbackSection)}`pullbackSection` and their lemmas
generalise declarations of AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/Picard/RelativePic.lean][RelativePic]: the source's
base-change map AlgebraicGeometry.Scheme.Modules.baseChangeMap, its identity lemma, its composition
lemma, the source's zero-section base change, its second-projection lemma, and its compatibility
lemma with the base-change map. There the category is that of schemes and the section is induced by
a section of $`\pi`; here the category is arbitrary and the section is induced by any lift of $`a`
through $`\pi`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[RelativePic]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/Picard/RelativePic.lean
-/

public section

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] {Y S T T' T'' : C}

/-- Base change of the second factor along $`k : T' \longrightarrow T` with $`k \gg a = a'`: the
morphism {lean}`pullback π a' ⟶ pullback π a` that is the identity on the first factor {lean}`Y` and
{lean}`k` on the second, namely {name}`pullback.map` with identities on {lean}`Y` and {lean}`S`. -/
noncomputable def pullback.mapSnd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') [HasPullback π a] [HasPullback π a'] : pullback π a' ⟶ pullback π a :=
  pullback.map π a' π a (𝟙 Y) k (𝟙 S) (by simp) (by simp [hk])

/-- Changing the second factor is the general pullback map with identities on the first factor
and on the base. -/
theorem pullback.mapSnd_def (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk =
      pullback.map π a' π a (𝟙 Y) k (𝟙 S) (by simp) (by simp [hk]) :=
  (rfl)

/-- Base change of the second factor is the identity on the first factor {lean}`Y`: it commutes with
the first projections. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_fst (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T) (hk : k ≫ a = a')
    [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk ≫ pullback.fst π a = pullback.fst π a' := by
  simp [pullback.mapSnd]

/-- Base change of the second factor along {lean}`k` is {lean}`k` on second factors: followed by the
second projection of {lean}`pullback π a`, it is the second projection of {lean}`pullback π a'`
followed by {lean}`k`. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_snd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T) (hk : k ≫ a = a')
    [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk ≫ pullback.snd π a = pullback.snd π a' ≫ k := by
  simp [pullback.mapSnd]

/-- Base change of the second factor along the identity is the identity. -/
@[simp]
theorem pullback.mapSnd_id (π : Y ⟶ S) (a : T ⟶ S) [HasPullback π a] :
    pullback.mapSnd π a a (𝟙 T) (by simp) = 𝟙 (pullback π a) := by
  rw [pullback.mapSnd, pullback.map_id]

/-- Base change of the second factor is compatible with composition: base change along
$`l : T'' \longrightarrow T'` followed by base change along $`k : T' \longrightarrow T` is base
change along $`l \gg k`. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_comp (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (a'' : T'' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') (l : T'' ⟶ T') (hl : l ≫ a' = a'') [HasPullback π a] [HasPullback π a']
    [HasPullback π a''] :
    pullback.mapSnd π a' a'' l hl ≫ pullback.mapSnd π a a' k hk =
      pullback.mapSnd π a a'' (l ≫ k) (by rw [Category.assoc, hk, hl]) := by
  ext <;> simp

/-- Base change of the second factor along a kernel pair $`a_1 a_2 : T' \longrightarrow T` of
$`p : T \longrightarrow S` is a kernel pair of the first projection
$`Y \times_S T \longrightarrow Y`. This is {name}`IsKernelPair.pullback` stated with
{name}`pullback.mapSnd`; for the two projections $`T \times_S T \longrightarrow T`, apply it to
{name}`IsKernelPair.of_hasPullback` for {lean}`p`. -/
theorem pullback.isKernelPair_mapSnd (π : Y ⟶ S) {p : T ⟶ S} {a₁ a₂ : T' ⟶ T}
    (h : IsKernelPair p a₁ a₂) [HasPullback π p] [HasPullback π (a₁ ≫ p)] :
    IsKernelPair (pullback.fst π p) (pullback.mapSnd π p _ a₁ rfl)
      (pullback.mapSnd π p _ a₂ h.w.symm) :=
  h.pullback π

/-- *The kernel pair of a base change is the base change of the kernel pair.* Let
$`p' : X' \longrightarrow Y'` be the base change of $`p : X \longrightarrow Y` along
$`v : Y' \longrightarrow Y`, with projection $`u : X' \longrightarrow X`, and let $`(a, b)` be a
kernel pair of {lean}`p`. Let $`a' b' : R' \longrightarrow X'` lie over {lean}`a` and {lean}`b`
along $`\rho : R' \longrightarrow R` and be equalized by {lean}`p'`. If {lean}`R'` is the pullback
of {lean}`a` and {lean}`u`, then $`(a', b')` is a kernel pair of {lean}`p'`. Mathlib's
{name}`IsKernelPair.pullback` is the case of the chosen pullbacks. -/
theorem _root_.CategoryTheory.IsKernelPair.of_isPullback {X Y X' Y' R R' : C} {p : X ⟶ Y}
    {p' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y} {a b : R ⟶ X} {a' b' : R' ⟶ X'} {ρ : R' ⟶ R}
    (hk : IsKernelPair p a b) (hp : IsPullback u p' p v) (ha : IsPullback ρ a' a u)
    (hb : b' ≫ u = ρ ≫ b) (w : a' ≫ p' = b' ≫ p') : IsKernelPair p' a' b' := by
  refine (IsPullback.of_right ?_ w.symm hp).flip
  rw [hb, ← hp.w]
  exact ha.paste_horiz hk.flip

/-- The section of {lean}`pullback.snd π a` induced by a lift {lean}`s` of {lean}`a` through
{lean}`π`: its first projection is {lean}`s` and its second projection is the identity of {lean}`T`.
-/
noncomputable def pullbackSection (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a)
    [HasPullback π a] : T ⟶ pullback π a :=
  pullback.lift s (𝟙 T) (by simp [hs])

/-- The first projection of the section induced by a lift {lean}`s` is {lean}`s`. -/
@[reassoc (attr := simp)]
theorem pullbackSection_fst (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] :
    pullbackSection π a s hs ≫ pullback.fst π a = s :=
  pullback.lift_fst _ _ _

/-- The section induced by a lift is a section of the second projection. -/
@[reassoc (attr := simp)]
theorem pullbackSection_snd (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] :
    pullbackSection π a s hs ≫ pullback.snd π a = 𝟙 T :=
  pullback.lift_snd _ _ _

/-- Naturality of {name}`pullbackSection` across {name}`pullback.mapSnd`: base change along
{lean}`k` carries the section induced by the lift $`k \gg s` of {lean}`a'` to {lean}`k` followed by
the section induced by {lean}`s`. -/
@[reassoc]
theorem pullbackSection_comp_mapSnd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] [HasPullback π a'] :
    pullbackSection π a' (k ≫ s) (by rw [Category.assoc, hs, hk]) ≫ pullback.mapSnd π a a' k hk =
      k ≫ pullbackSection π a s hs := by
  ext <;> simp

end CategoryTheory.Limits
