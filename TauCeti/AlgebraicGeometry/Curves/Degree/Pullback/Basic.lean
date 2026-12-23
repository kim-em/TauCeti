/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Noetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a pullback along a finite morphism of curves

Let $`k` be a field, $`C` an integral proper curve over $`k` with finite-dimensional
$`H^0(C, \mathcal{O}_C)` and $`H^1(C, \mathcal{O}_C)`, possibly singular, and
$`g : C' \longrightarrow C` a finite flat morphism over $`k` of constant rank $`n`, where
$`H^0(C', \mathcal{O}_{C'})` and $`H^1(C', \mathcal{O}_{C'})` are finite-dimensional. Then pulling
back along $`g` multiplies degrees by $`n`:

$`\deg_k(g^* L) = n \cdot \deg_k L`

for every line bundle $`L` on $`C`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq)}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`).
Writing $`L \cong \mathcal{O}_C(E) \otimes \mathcal{O}_C(F)^{-1}` with $`E` and $`F` effective
Cartier divisors, the inverse images $`g^{-1} E` and $`g^{-1} F` are effective Cartier divisors on
$`C'` because $`g` is flat, and
$`\dim_k \Gamma(g^{-1} E, \mathcal{O}) = n \cdot \dim_k \Gamma(E, \mathcal{O})` because
$`g^{-1} E \longrightarrow E` is finite flat of rank $`n`
({name}`AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`).

For a finite dominant morphism $`g : C' \longrightarrow C` from an integral scheme, flat or not, the
same argument gives $`\deg_k(g^* L) = [K(C') : K(C)] \cdot \deg_k L`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant)}`LineBundleClass.eulerDegree_pullback_of_isDominant`).
Here $`g^{-1} E` is an effective Cartier divisor because $`C'` is integral and $`g` dominant, and
the projection formula for orders of vanishing gives
$`\dim_k \Gamma(g^{-1} E, \mathcal{O}) = [K(C') : K(C)] \cdot \dim_k \Gamma(E, \mathcal{O})`
({name}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.finrank_comap_subschemeι_comp`),
even at the singular points of $`C`, where $`g` need not be flat. A finite modification, such as the
normalization of $`C`, induces an isomorphism of function fields, so it preserves degrees
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isModification)}`LineBundleClass.eulerDegree_pullback_of_isModification`).

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq)}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`:
  $`\deg(g^* L) = n \cdot \deg L` for a finite flat morphism $`g` of constant rank $`n` onto an
  integral proper curve.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant)}`LineBundleClass.eulerDegree_pullback_of_isDominant`:
  $`\deg(g^* L) = [K(C') : K(C)] \cdot \deg L` for a finite dominant morphism from an integral
  scheme onto an integral proper curve.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isModification)}`LineBundleClass.eulerDegree_pullback_of_isModification`:
  $`\deg(g^* L) = \deg L` for a finite modification $`g` from an integral scheme onto an integral
  proper curve.

## References

* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees on
  proper curves.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 7.3 (the degree of the pullback of
  a divisor along a finite morphism of curves).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable (k : Type u) [Field k] {C C' : Scheme.{u}} [C.Over (Spec (.of k))]
  [C'.Over (Spec (.of k))] (g : C' ⟶ C) [g.IsOver (Spec (.of k))] [IsFinite g]

section Divisor

variable {I : C.IdealSheafData} [IsFinite (I.subschemeι ≫ C ↘ Spec (.of k))]

/-- The inverse image along {lean}`g` of a closed subscheme finite over {lean}`k` is finite over
{lean}`k`. -/
private lemma isFinite_comap_subschemeι_comp :
    IsFinite ((I.comap g).subschemeι ≫ C' ↘ Spec (.of k)) :=
  comp_over g (Spec (.of k)) ▸ I.isFinite_comap_subschemeι_comp _ g

variable [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

/-- The ideal sheaf $`\mathcal{O}_{C'}(-g^{-1} D)` of the inverse image of an effective Cartier
divisor $`D` finite over {lean}`k` has degree $`-n \cdot \dim_k \Gamma(D, \mathcal{O}_D)` on
{lean}`C'` when $`g^{-1} D` has rank {lean}`n` times that of $`D`. -/
private lemma eulerDegree_comap_toInvertibleSheaf (hI : (I.comap g).IsEffectiveCartier) {n : ℕ}
    (s : Spec (.of k)) (hn : ((I.comap g).subschemeι ≫ g ≫ C ↘ Spec (.of k)).finrank s =
      n * (I.subschemeι ≫ C ↘ Spec (.of k)).finrank s) :
    hI.toInvertibleSheaf.eulerDegree k =
      -(n * ((I.subschemeι ≫ C ↘ Spec (.of k)).finrank s : ℤ)) := by
  have := isFinite_comap_subschemeι_comp k g (I := I)
  rw [hI.eulerDegree_toInvertibleSheaf k _ s, ← comp_over g (Spec (.of k)), hn]
  push_cast
  ring

end Divisor

section Curve

variable [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

/-- If inverse images along {lean}`g` of effective Cartier divisors finite over {lean}`k` are
effective Cartier divisors whose degrees are {lean}`n` times the original ones, then pulling back
along {lean}`g` multiplies the degree of every line-bundle class on {lean}`C` by {lean}`n`. -/
private lemma eulerDegree_pullback_of_finrank_comap {n : ℕ}
    (h : ∀ I : C.IdealSheafData, I.IsEffectiveCartier →
      IsFinite (I.subschemeι ≫ C ↘ Spec (.of k)) → (I.comap g).IsEffectiveCartier ∧
        ((I.comap g).subschemeι ≫ g ≫ C ↘ Spec (.of k)).finrank default =
          n * (I.subschemeι ≫ C ↘ Spec (.of k)).finrank default)
    (a : LineBundleClass C) : eulerDegree k (pullback g a) = n * eulerDegree k a := by
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  obtain ⟨E, F, hE, hF, rfl⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k))) a
  have hI := hE.isEffectiveCartier_sectionsIdealSheaf
  have hJ := hF.isEffectiveCartier_sectionsIdealSheaf
  have : IsFinite (hE.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)) :=
    hI.isFinite_subschemeι_comp
  have : IsFinite (hF.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)) :=
    hJ.isFinite_subschemeι_comp
  obtain ⟨hI', hIn⟩ := h _ hI inferInstance
  obtain ⟨hJ', hJn⟩ := h _ hJ inferInstance
  -- `𝒪_C(E) ⊗ 𝒪_C(F)⁻¹` is `𝒪_C(-F) ⊗ 𝒪_C(-E)⁻¹`, and its pullback is
  -- `𝒪_{C'}(-g⁻¹ F) ⊗ 𝒪_{C'}(-g⁻¹ E)⁻¹`.
  have ha : E.toLineBundleClass * F.toLineBundleClass⁻¹ =
      mk hJ.toInvertibleSheaf * (mk hI.toInvertibleSheaf)⁻¹ := by
    rw [hE.mk_toInvertibleSheaf_sectionsIdealSheaf, hF.mk_toInvertibleSheaf_sectionsIdealSheaf,
      inv_inv, mul_comm]
  have := isFinite_comap_subschemeι_comp k g (I := hE.sectionsIdealSheaf)
  -- `𝒪_{C'}(-g⁻¹ F)` has finite-dimensional `H⁰` and `H¹`, as `𝒪_{C'}` does.
  have hfin (i : ℕ) (hi : i < 2) :
      FiniteDimensional k (Cohomology hJ'.toInvertibleSheaf.obj i) := by
    have := isFinite_comap_subschemeι_comp k g (I := hF.sectionsIdealSheaf)
    rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact (hF.sectionsIdealSheaf.comap g).finiteDimensional_cohomology_sheaf k hi
  have := hfin 0 (by norm_num)
  have := hfin 1 (by norm_num)
  -- Both sides are now computed by the degrees `dim_k Γ(E, 𝒪_E)` and `dim_k Γ(F, 𝒪_F)`.
  have hdeg : eulerDegree k (mk hJ.toInvertibleSheaf * (mk hI.toInvertibleSheaf)⁻¹) =
      ((hE.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)).finrank default : ℤ) -
        (hF.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)).finrank default := by
    rw [eulerDegree_mul_of_isIntegral, eulerDegree_inv_of_isIntegral, eulerDegree_mk,
      eulerDegree_mk, hI.eulerDegree_toInvertibleSheaf k _ default,
      hJ.eulerDegree_toInvertibleSheaf k _ default]
    ring
  have hdeg' : eulerDegree k (pullback g (mk hJ.toInvertibleSheaf * (mk hI.toInvertibleSheaf)⁻¹)) =
      n * ((hE.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)).finrank default : ℤ) -
        n * ((hF.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)).finrank default : ℤ) := by
    rw [pullback_mul, pullback_inv, hJ.pullback_mk_toInvertibleSheaf hJ',
      hI.pullback_mk_toInvertibleSheaf hI',
      hI'.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf k _ hJ'.toInvertibleSheaf,
      eulerDegree_comap_toInvertibleSheaf k g hI' default hIn,
      eulerDegree_comap_toInvertibleSheaf k g hJ' default hJn]
    ring
  rw [ha, hdeg', hdeg]
  ring

/-- *The degree of a pullback along a finite flat morphism.* Let {lean}`C` be an integral scheme,
proper over {lean}`k` with fibres of dimension at most one and with finite-dimensional
$`H^0(C, \mathcal{O}_C)` and $`H^1(C, \mathcal{O}_C)`, and let $`g : C' \longrightarrow C` be a
finite flat morphism over {lean}`k` of constant rank {lean}`n`, where $`H^0(C', \mathcal{O}_{C'})`
and $`H^1(C', \mathcal{O}_{C'})` are finite-dimensional. Then $`\deg(g^* L) = n \cdot \deg L` for
every line-bundle class on {lean}`C`. The curve {lean}`C` may be singular, and {lean}`C'` may be
singular, reducible or nonreduced. -/
theorem eulerDegree_pullback_of_finrank_eq [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (a : LineBundleClass C) : eulerDegree k (pullback g a) = n * eulerDegree k a :=
  eulerDegree_pullback_of_finrank_comap k g (fun I hI _ ↦
    ⟨hI.comap g, I.finrank_comap_subschemeι_comp _ g hg default⟩) a

/-- *The degree of a pullback along a finite dominant morphism.* Let {lean}`C` be as in
{name}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`, possibly singular, and let
$`g : C' \longrightarrow C` be a finite dominant morphism over {lean}`k` from an integral scheme
with finite-dimensional $`H^0(C', \mathcal{O}_{C'})` and $`H^1(C', \mathcal{O}_{C'})`. Then
$`\deg(g^* L) = [K(C') : K(C)] \cdot \deg L` for every line-bundle class on {lean}`C`, the degree of
{lean}`g` being that of the function field of {lean}`C'` over the image of the function field of
{lean}`C`. The morphism {lean}`g` need not be flat, as for the normalization of a singular curve. -/
theorem eulerDegree_pullback_of_isDominant [IsIntegral C'] [IsDominant g] (a : LineBundleClass C) :
    eulerDegree k (pullback g a) =
      Module.finrank g.functionFieldMap.hom.fieldRange C'.functionField * eulerDegree k a := by
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  exact eulerDegree_pullback_of_finrank_comap k g (fun I hI _ ↦
    ⟨hI.comap_of_isDominant g, hI.finrank_comap_subschemeι_comp g _ default⟩) a

/-- *Degrees are invariant under finite modifications.* Let {lean}`C` be as in
{name}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`, possibly singular, and let
$`g : C' \longrightarrow C` be a finite modification over {lean}`k` from an integral scheme with
finite-dimensional $`H^0(C', \mathcal{O}_{C'})` and $`H^1(C', \mathcal{O}_{C'})`, for instance the
normalization of {lean}`C`. Then $`\deg(g^* L) = \deg L` for every line-bundle class on {lean}`C`.
-/
theorem eulerDegree_pullback_of_isModification [IsIntegral C'] [IsModification g]
    (a : LineBundleClass C) : eulerDegree k (pullback g a) = eulerDegree k a := by
  rw [eulerDegree_pullback_of_isDominant k g a, ← Scheme.Hom.topologicalDegree_toRationalMap,
    IsModification.topologicalDegree_toRationalMap, Nat.cast_one, one_mul]

end Curve

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
