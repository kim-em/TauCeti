/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the connecting map in group homology

Mathlib's {name}`groupHomology.δ` is the connecting map $`H_i(G, X_3) \longrightarrow H_j(G, X_1)`,
$`j + 1 = i`, of the long exact sequence of a short exact sequence $`X` of $`G`-representations.
This file shows it is natural with respect to change of group: given a group homomorphism $`f` from
$`G` to $`H`, a short exact sequence $`Y` of $`H`-representations, and a morphism
$`\Phi : X \longrightarrow \operatorname{Res}_f Y` of short complexes, the square

$`H_i(G, X_3) \longrightarrow H_j(G, X_1)`
$`\qquad\downarrow\qquad\qquad\qquad\downarrow`
$`H_i(H, Y_3) \longrightarrow H_j(H, Y_1)`

formed by the two connecting maps and the change-of-group maps given by {name}`groupHomology.map`
along $`f` on the components $`\tau_i` of $`\Phi` commutes.

Taking $`f` to be the identity recovers naturality of $`\delta` for a morphism of short exact
sequences of $`G`-representations. The general case is what compares connecting maps across a change
of group, for instance across Shapiro's isomorphism, whose inverse is the change-of-group map along
a subgroup inclusion
({name (scope := "TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro")}`TauCeti.groupHomology.indIso_inv`).

## Main definitions

* {forward}`TauCeti.groupHomology.chainsMapShortComplex`: the morphism of short complexes of chain
  complexes induced by a morphism $`X \longrightarrow \operatorname{Res}_f Y` along a group
  homomorphism $`f` from $`G` to $`H`; its components are given by {name}`groupHomology.chainsMap`
  along $`f` on the components $`\tau_i` of $`\Phi`
  ({forward (full := TauCeti.groupHomology.chainsMapShortComplex_τ₁)}`chainsMapShortComplex_τ₁` and
  its siblings).

## Main results

* {forward}`TauCeti.groupHomology.δ_naturality`: the connecting map of group homology commutes with
  change-of-group maps.
-/

public section

universe u

open CategoryTheory Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  (f : G →* H) {X : ShortComplex (Rep.{u} k G)} {Y : ShortComplex (Rep.{u} k H)}

/-- A morphism $`\Phi : X \longrightarrow \operatorname{Res}_f Y` of short complexes of
representations, along a group homomorphism {lean}`f : G →* H`, induces a morphism between the short
complexes of inhomogeneous chain complexes, given in each position by
{name}`groupHomology.chainsMap` along {lean}`f`.
-/
noncomputable def chainsMapShortComplex (Φ : X ⟶ Y.map (resFunctor f)) :
    X.map (chainsFunctor k G) ⟶ Y.map (chainsFunctor k H) where
  τ₁ := chainsMap f Φ.τ₁
  τ₂ := chainsMap f Φ.τ₂
  τ₃ := chainsMap f Φ.τ₃
  -- The middle terms of the `Eq.trans` chains agree only up to definitional unfolding:
  -- `chainsMap_comp` composes along `(MonoidHom.id H).comp f` and `f.comp (MonoidHom.id G)`,
  -- which unfold to `f`; `resFunctor (MonoidHom.id _)` acts as the identity on morphisms; and
  -- `(Y.map (resFunctor f)).f` unfolds to `(resFunctor f).map Y.f`. Mathlib's `chainsFunctor`
  -- relies on the same unfolding (its `map_comp` is `chainsMap_comp (MonoidHom.id G)
  -- (MonoidHom.id G)`), so no dependent rewrite through `groupHomology.congr` is needed.
  comm₁₂ :=
    (chainsMap_comp f (MonoidHom.id H) Φ.τ₁ Y.f).symm.trans
      ((congrArg (chainsMap f) Φ.comm₁₂).trans (chainsMap_comp (MonoidHom.id G) f X.f Φ.τ₂))
  comm₂₃ :=
    (chainsMap_comp f (MonoidHom.id H) Φ.τ₂ Y.g).symm.trans
      ((congrArg (chainsMap f) Φ.comm₂₃).trans (chainsMap_comp (MonoidHom.id G) f X.g Φ.τ₃))

/-- The first component of {lean}`chainsMapShortComplex f Φ` is the chain map induced by the pair
{lean}`(f, Φ.τ₁)`. -/
@[simp]
theorem chainsMapShortComplex_τ₁ (Φ : X ⟶ Y.map (resFunctor f)) :
    (chainsMapShortComplex f Φ).τ₁ = chainsMap f Φ.τ₁ :=
  (rfl)

/-- The second component of {lean}`chainsMapShortComplex f Φ` is the chain map induced by the pair
{lean}`(f, Φ.τ₂)`. -/
@[simp]
theorem chainsMapShortComplex_τ₂ (Φ : X ⟶ Y.map (resFunctor f)) :
    (chainsMapShortComplex f Φ).τ₂ = chainsMap f Φ.τ₂ :=
  (rfl)

/-- The third component of {lean}`chainsMapShortComplex f Φ` is the chain map induced by the pair
{lean}`(f, Φ.τ₃)`. -/
@[simp]
theorem chainsMapShortComplex_τ₃ (Φ : X ⟶ Y.map (resFunctor f)) :
    (chainsMapShortComplex f Φ).τ₃ = chainsMap f Φ.τ₃ :=
  (rfl)

/-- *The connecting map of group homology is natural with respect to change of group.* For short
exact sequences {lean}`X` of {lean}`G`-representations and {lean}`Y` of {lean}`H`-representations,
and a morphism $`\Phi : X \longrightarrow \operatorname{Res}_f Y` along {lean}`f : G →* H`, the
connecting maps commute with the change-of-group maps {name}`groupHomology.map` along {lean}`f`. -/
@[reassoc]
theorem δ_naturality (hX : X.ShortExact) (hY : Y.ShortExact) (Φ : X ⟶ Y.map (resFunctor f))
    (i j : ℕ) (hij : j + 1 = i) :
    δ hX i j hij ≫ map f Φ.τ₁ j = map f Φ.τ₃ i ≫ δ hY i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (chainsMapShortComplex f Φ)
    (map_chainsFunctor_shortExact hX) (map_chainsFunctor_shortExact hY) i j hij

end TauCeti.groupHomology
