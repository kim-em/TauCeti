/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Fppf
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois coverings of schemes

A morphism of schemes $`c : W \longrightarrow Z`, with a finite group $`\Delta` acting on $`W` by
automorphisms through $`a`, a group homomorphism from $`\Delta` to $`\operatorname{Aut} W`, is a
_Galois covering_ if every element of $`\Delta` acts over $`Z`, $`c` is surjective, and on points
with values in fields of characteristic zero, two points with the same image under $`c` differ by a
unique element of $`\Delta`. This is a pointwise condition, made for coverings whose geometry is
only controlled through such points; it does not ask $`c` to be finite or etale.

## Main definitions and results

* {forward}`TauCeti.SchemeAction.IsGaloisCovering`: Galois coverings with a finite group.
* {forward}`TauCeti.SchemeAction.IsGaloisCovering.eq_one_of_comp_eq`: the action is free on points
  with values in fields of characteristic zero.
* {forward}`TauCeti.SchemeAction.IsGaloisCovering.of_isIso`: an isomorphism is a Galois covering
  with a trivial group.
* {forward}`TauCeti.SchemeAction.isGaloisCovering_projection_of_free`: the quotient projection of a
  free action of a finite group is a Galois covering.

## Attribution

Adapted from the source's Galois covering predicate New.Variety.IsGaloisCovering in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit 72fead1), file
[grh/src/Lib/Cohomology/Etale/Basic.lean][Basic],
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean;
Apache 2.0, Copyright 2026 Anthropic, PBC. There the covering is a morphism of schemes over a base
$`\operatorname{Spec} R` and the group acts through endomorphisms over the base; here it is a
morphism of schemes, the group acts through automorphisms ($`\operatorname{Aut} W`), and the test
fields live in the universe of the schemes.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.InvariantQuotient

universe u v

namespace TauCeti.SchemeAction

variable {W Z : Scheme.{u}} (c : W ⟶ Z) {Δ : Type v} [Group Δ] (a : Δ →* Aut W)

/-- $`c : W \longrightarrow Z` is a Galois covering with the finite group {lean}`Δ`, which acts on
{lean}`W` by automorphisms through {lean}`a`: every automorphism $`a \delta` lies over {lean}`Z`,
{lean}`c` is surjective, and two points of {lean}`W` with values in a field of characteristic zero
and with the same image under {lean}`c` differ by a unique element of {lean}`Δ`. -/
structure IsGaloisCovering [Finite Δ] : Prop where
  /-- Every $`\delta \in \Delta` acts over {lean}`Z`: the automorphism {lean}`a δ` followed by
  {lean}`c` is {lean}`c`. -/
  comp_eq (δ : Δ) : (a δ).asIso.hom ≫ c = c
  /-- The morphism {lean}`c` is surjective. -/
  surjective : Surjective c
  /-- Two points with values in a field of characteristic zero with the same image under {lean}`c`
  differ by a unique element of {lean}`Δ`. -/
  existsUnique_comp_eq_of_comp_eq (k : Type u) [Field k] [CharZero k]
    (x y : Spec (CommRingCat.of k) ⟶ W) : x ≫ c = y ≫ c → ∃! δ : Δ, x ≫ (a δ).asIso.hom = y

namespace IsGaloisCovering

attribute [reassoc (attr := simp)] comp_eq

variable {c a} [Finite Δ]

/-- The action of {lean}`Δ` is free on points with values in fields of characteristic zero: an
element fixing such a point is the identity. -/
theorem eq_one_of_comp_eq (h : IsGaloisCovering c a) {k : Type u} [Field k] [CharZero k]
    {x : Spec (CommRingCat.of k) ⟶ W} {δ : Δ} (hδ : x ≫ (a δ).asIso.hom = x) : δ = 1 :=
  (h.existsUnique_comp_eq_of_comp_eq k x x rfl).unique hδ (by simp)

/-- An isomorphism is a Galois covering with a trivial group. -/
theorem of_isIso [IsIso c] [Subsingleton Δ] : IsGaloisCovering c a where
  comp_eq δ := by simp [Subsingleton.elim δ 1]
  surjective := inferInstance
  existsUnique_comp_eq_of_comp_eq k _ _ x y hxy :=
    ⟨1, by simpa using (cancel_mono c).1 hxy, fun δ _ ↦ Subsingleton.elim δ 1⟩

end IsGaloisCovering

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- *The quotient projection of a free action is a Galois covering.* If a finite group acts on
{lean}`X` by automorphisms, with an invariant affine cover by opens on which the action is free
(every $`g \ne 1` generates the unit ideal by the differences $`g \cdot f - f`), then the quotient
projection $`X \longrightarrow X/G` is a Galois covering with the group {lean}`G`. -/
theorem isGaloisCovering_projection_of_free (hσ : HasInvariantAffineCover σ)
    (hG : ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.val ∧
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun f : Γ(X, U.val) ↦ g • f - f) = ⊤) :
    IsGaloisCovering (projection σ hσ) σ where
  comp_eq := asIso_hom_projection hσ
  surjective := inferInstance
  existsUnique_comp_eq_of_comp_eq k _ _ x y hxy := by
    obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_projection_eq hσ hxy
    refine ⟨g, hg, fun g' hg' ↦ ?_⟩
    -- The points `x ≫ ι g` and `x ≫ ι g'` of `∐_g X` agree in the kernel pair of the projection.
    have hpb := isPullback_projection_of_free hσ hG
    have heq : x ≫ Sigma.ι (fun _ : G ↦ X) g' = x ≫ Sigma.ι (fun _ : G ↦ X) g :=
      hpb.hom_ext (by simp) (by simp [hg, hg'])
    -- The summands of `∐_g X` are disjoint, and `Spec k` has a point.
    have hpt := congr($heq (default : Spec (CommRingCat.of k)))
    simp only [Scheme.Hom.comp_apply, sigmaι_eq_iff] at hpt
    exact (Sigma.mk.inj hpt).1

end TauCeti.SchemeAction
