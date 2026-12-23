/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
public import TauCeti.AlgebraicGeometry.VectorBundle.Reduced
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of locally free quotients of the differentials

Let $`X` be a scheme locally of finite presentation over $`\operatorname{Spec} k` and
$`q : \Omega_{X/k} \longrightarrow E` a locally free quotient of rank $`d`. At a point $`x` of the
smooth locus of dimension $`d`, $`X_{\mathrm{sm}}^{(d)}`, the stalk map of $`q` is a surjection
$`\Omega_{\mathcal{O}_{X,x}/k} \to E_x` between free $`\mathcal{O}_{X,x}`-modules of rank $`d`,
hence bijective. If moreover $`X` is reduced and $`X_{\mathrm{sm}}^{(d)}` is dense, then any two
locally free quotients $`q_1 : \Omega_{X/k} \longrightarrow E_1` and
$`q_2 : \Omega_{X/k} \longrightarrow E_2` of rank $`d` have the same kernel: there is a unique
isomorphism $`E_1 \cong E_2` carrying $`q_1` to $`q_2`. This is
{name}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.existsUnique_iso_comp_eq` applied to the
stalkwise injectivity on the dense subset $`X_{\mathrm{sm}}^{(d)}`.

Both hypotheses pass to open subschemes: the smooth locus of dimension $`d` of an open subscheme
$`U` is the trace of $`X_{\mathrm{sm}}^{(d)}`, hence dense in $`U`, and $`U` is reduced. So
uniqueness holds on every open subscheme, in particular on the overlaps of an open cover, which is
what glueing locally free quotients along a cover needs.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.stalkₗ_bijective_of_mem_smoothLocusOfDim`: a locally free
  quotient of rank $`d` of $`\Omega_{X/k}` is bijective on the stalks at the points of
  $`X_{\mathrm{sm}}^{(d)}`;
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_iso_comp_eq_of_dense_smoothLocusOfDim`: on a
  reduced scheme with dense $`X_{\mathrm{sm}}^{(d)}`, two locally free quotients of rank $`d` of
  $`\Omega_{X/k}` differ by a unique isomorphism of their targets.
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_iso_comp_eq_of_isOpenImmersion`: on a reduced
  scheme with dense $`X_{\mathrm{sm}}^{(d)}`, uniqueness holds on every open subscheme.

## References

* A. Nobile, _Notes on Nash modification_, Section 2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of k))] {d : ℕ}

/-- *Locally free quotients are bijective on the smooth locus of dimension {lean}`d`.* A locally
free quotient $`q : \Omega_{X/k} \longrightarrow E` of rank {lean}`d` is bijective on the stalk at
every point of $`X_{\mathrm{sm}}^{(d)}`: there it is a surjection between free modules of rank
{lean}`d` over the local ring. -/
theorem stalkₗ_bijective_of_mem_smoothLocusOfDim (E : FiniteLocallyFreeSheaf.FixedRank X d)
    (q : X.relativeDifferentials k ⟶ E.obj.obj) [Epi q] {x : X}
    (hx : x ∈ smoothLocusOfDim k X d) : Function.Bijective (q.stalkₗ x) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hx
  let b := Module.finBasisOfFinrankEq _ _
    ((FiniteLocallyFreeSheaf.finrank_stalk E.obj x).trans (E.rank_apply x))
  -- Both stalks are free of rank `d`, so they are isomorphic; a surjection between isomorphic
  -- finitely generated modules is bijective.
  let ψ := (X.relativeDifferentialsStalkEquiv k x) ≪≫ₗ e ≪≫ₗ b.equivFun.symm
  exact OrzechProperty.bijective_of_surjective_of_injective ψ.toLinearMap (q.stalkₗ x)
    ψ.injective (q.stalkₗ_surjective_of_epi x)

/-- *Uniqueness of locally free quotients of the differentials.* On a reduced scheme {lean}`X` whose
smooth locus of dimension {lean}`d` is dense, two locally free quotients
$`q_1 : \Omega_{X/k} \longrightarrow E_1` and $`q_2 : \Omega_{X/k} \longrightarrow E_2` of rank
{lean}`d` have the same kernel: there is a unique isomorphism $`E_1 \cong E_2` carrying {lean}`q₁`
to {lean}`q₂`. -/
theorem existsUnique_iso_comp_eq_of_dense_smoothLocusOfDim [IsReduced X]
    (hX : Dense (smoothLocusOfDim k X d : Set X)) (E₁ E₂ : FiniteLocallyFreeSheaf.FixedRank X d)
    (q₁ : X.relativeDifferentials k ⟶ E₁.obj.obj) (q₂ : X.relativeDifferentials k ⟶ E₂.obj.obj)
    [Epi q₁] [Epi q₂] : ∃! e : E₁.obj.obj ≅ E₂.obj.obj, q₁ ≫ e.hom = q₂ :=
  FiniteLocallyFreeSheaf.existsUnique_iso_comp_eq hX hX q₁ q₂
    (fun _ hx ↦ (stalkₗ_bijective_of_mem_smoothLocusOfDim E₁ q₁ hx).injective)
    (fun _ hx ↦ (stalkₗ_bijective_of_mem_smoothLocusOfDim E₂ q₂ hx).injective)

/-- *Uniqueness of locally free quotients on open subschemes.* On a reduced scheme {lean}`X` whose
smooth locus of dimension {lean}`d` is dense, two locally free quotients of rank {lean}`d` of
$`\Omega_{U/k}`, for an open subscheme $`f : U \longrightarrow X` over $`\operatorname{Spec} k`,
differ by a unique isomorphism of their targets. Applied to the overlaps of an open cover, this
makes local quotients agree on overlaps. -/
theorem existsUnique_iso_comp_eq_of_isOpenImmersion [IsReduced X]
    (hX : Dense (smoothLocusOfDim k X d : Set X)) {U : Scheme.{u}} [U.Over (Spec (.of k))]
    [LocallyOfFinitePresentation (U ↘ Spec (.of k))] (f : U ⟶ X) [IsOpenImmersion f]
    [f.IsOver (Spec (.of k))] (E₁ E₂ : FiniteLocallyFreeSheaf.FixedRank U d)
    (q₁ : U.relativeDifferentials k ⟶ E₁.obj.obj) (q₂ : U.relativeDifferentials k ⟶ E₂.obj.obj)
    [Epi q₁] [Epi q₂] : ∃! e : E₁.obj.obj ≅ E₂.obj.obj, q₁ ≫ e.hom = q₂ :=
  have := isReduced_of_isOpenImmersion f
  existsUnique_iso_comp_eq_of_dense_smoothLocusOfDim
    (dense_smoothLocusOfDim_of_isOpenImmersion f hX) E₁ E₂ q₁ q₂

end TauCeti.AlgebraicGeometry
