/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.RingTheory.Grassmannian.Chart.Plucker
public import TauCeti.RingTheory.Grassmannian.Plucker
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Plücker morphism of the Grassmannian scheme

Let $`M` be a module over a commutative ring $`R` and $`k` a natural number. This file constructs
the *Plücker morphism* $`G(k, M) \to G(1, \bigwedge^k M)` over $`\operatorname{Spec} R` between the
Grassmannian schemes {name}`Module.Grassmannian.scheme` applied to $`R`, $`M`, $`k` and to $`R`,
$`\bigwedge^k M`, $`1`, the latter the projective bundle $`P(\bigwedge^k M)` of rank-one quotients.
On points over an $`R`-algebra $`A` it sends the point classifying
$`N \subseteq A \otimes_{R} M` to the point classifying the kernel of
$`\bigwedge^k_A (A \otimes_{R} M) \to \bigwedge^k_A ((A \otimes_{R} M) / N)`, read in
$`A \otimes_{R} \bigwedge^k M` ({name}`Module.Grassmannian.pluckerBaseChange`): the universal
exterior-power quotient $`\bigwedge^k (A \otimes_{R} M) \to \bigwedge^k Q = \det Q`, where
$`Q = (A \otimes_{R} M) / N` is the universal quotient.

The point map is natural in $`A` ({name}`Module.Grassmannian.pluckerBaseChange_map`), so it is
composition with a morphism of schemes ({name}`Module.Grassmannian.homOfPoints`).

On the chart of $`G(k, M)` at $`x \colon \operatorname{Fin}(k) \to M`, the Plücker morphism is
$`\operatorname{Spec}` of the Plücker map on charts
{name}`Module.Grassmannian.ChartAlgebra.pluckerChartHom` applied to $`R` and $`x` followed by the
chart of $`G(1, \bigwedge^k M)` at $`x_1 \land \cdots \land x_k`; since that ring map is surjective,
$`\operatorname{Spec}` of it is a closed immersion.

The preimage of the chart at $`x_1 \land \cdots \land x_k` is the chart at $`x`: a point lies in
either chart exactly when its residue-field point does, and over a field the images of
$`x_1, \ldots, x_k` span the universal quotient $`Q` exactly when their wedge spans
$`\bigwedge^k Q`. So the square of charts is cartesian, and since the charts at the wedges
$`x_1 \land \cdots \land x_k` cover $`G(1, \bigwedge^k M)`, the Plücker morphism is a closed
immersion, for every module $`M`.

## Main definitions

* {forward}`Module.Grassmannian.pluckerHom` applied to $`R`, $`M` and $`k`: the Plücker morphism
  $`G(k, M) \to G(1, \bigwedge^k M)`.

## Main results

* {forward}`Module.Grassmannian.toSchemeHom_comp_pluckerHom`: the characterisation of
  {forward (full := Module.Grassmannian.pluckerHom)}`pluckerHom` on points.
* {forward}`Module.Grassmannian.pluckerHom_toSpec`:
  {forward (full := Module.Grassmannian.pluckerHom)}`pluckerHom` lies over $`\operatorname{Spec} R`.
* {forward}`Module.Grassmannian.specMap_pluckerChartHom_chartι`:
  {forward (full := Module.Grassmannian.pluckerHom)}`pluckerHom` on the standard charts.
* {forward}`Module.Grassmannian.isClosedImmersion_specMap_pluckerChartHom`: $`\operatorname{Spec}`
  of the Plücker map on charts {name}`Module.Grassmannian.ChartAlgebra.pluckerChartHom` applied to
  $`R` and $`x` is a closed immersion, since that ring map is surjective.
* {forward}`Module.Grassmannian.pluckerHom_preimage_opensRange_chartι`: the preimage under
  {forward (full := Module.Grassmannian.pluckerHom)}`pluckerHom` of the chart at
  $`x_1 \land \cdots \land x_k` is the chart at $`x`.
* {forward}`Module.Grassmannian.iSup_opensRange_chartι_ιMulti`: the charts at the wedges cover
  $`G(1, \bigwedge^k M)`.
* {forward}`Module.Grassmannian.isPullback_pluckerHom_chartι`: the square of charts is cartesian.
* {forward}`Module.Grassmannian.isClosedImmersion_pluckerHom`: *the Plücker morphism is a closed
  immersion.*

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7, for
  the Grassmannian and its Plücker embedding.
* U. Görtz, T. Wedhorn, _Algebraic Geometry I_ (Vieweg+Teubner, 2010), Chapter 8, for the
  standard charts of the Grassmannian and the Plücker embedding.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

-- the naturality of the point map of `pluckerHom`
private lemma toSchemeHom_pluckerBaseChange_map (S T : Type u) [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] (f : S →ₐ[R] T) (N : G(k, S ⊗[R] M; S)) :
    toSchemeHom (pluckerBaseChange (map f N)) =
      Spec.map (CommRingCat.ofHom (f : S →+* T)) ≫ toSchemeHom (pluckerBaseChange N) := by
  rw [pluckerBaseChange_map, toSchemeHom_map]

variable (R M k) in
/-- *The Plücker morphism* $`G(k, M) \to G(1, \bigwedge^k M)` over $`\operatorname{Spec} R`: it
sends the point classifying $`N \subseteq A \otimes_{R} M` over an {lean}`R`-algebra $`A` to the
point classifying the kernel of
$`\bigwedge^k (A \otimes_{R} M) \to \bigwedge^k ((A \otimes_{R} M) / N)`, read in
$`A \otimes_{R} \bigwedge^k M` ({forward}`Module.Grassmannian.toSchemeHom_comp_pluckerHom`). -/
noncomputable def pluckerHom : scheme R M k ⟶ scheme R (⋀[R]^k M) 1 :=
  homOfPoints (fun _ _ _ N ↦ toSchemeHom (pluckerBaseChange N)) toSchemeHom_pluckerBaseChange_map

variable {A : Type u} [CommRing A] [Algebra R A]

/-- *{name}`pluckerHom` on points.* The morphism classifying {lean}`N` over an {lean}`R`-algebra
{lean}`A`, composed with {name}`pluckerHom`, classifies the Plücker point of {lean}`N`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_comp_pluckerHom (N : G(k, A ⊗[R] M; A)) :
    toSchemeHom N ≫ pluckerHom R M k = toSchemeHom (pluckerBaseChange N) :=
  toSchemeHom_comp_homOfPoints _ toSchemeHom_pluckerBaseChange_map N

variable (R M k) in
/-- {name}`pluckerHom` lies over $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem pluckerHom_toSpec : pluckerHom R M k ≫ toSpec R (⋀[R]^k M) 1 = toSpec R M k := by
  refine scheme_hom_ext fun A _ _ N ↦ ?_
  rw [toSchemeHom_comp_pluckerHom_assoc, toSchemeHom_toSpec, toSchemeHom_toSpec]

variable (R M k) in
/-- The Plücker morphism is a morphism over the coefficient ring. -/
instance instIsOverPluckerHom : (pluckerHom R M k).IsOver (Spec (.of R)) :=
  ⟨by simpa only [over_scheme] using pluckerHom_toSpec R M k⟩

open ChartAlgebra

variable (R) in
/-- *The Plücker morphism on charts.* On the chart of $`G(k, M)` at {lean}`x`, the Plücker morphism
is {name}`Spec` of {lean}`pluckerChartHom R x` followed by the chart of $`G(1, \bigwedge^k M)` at
$`x_1 \land \cdots \land x_k`. -/
@[reassoc]
theorem specMap_pluckerChartHom_chartι (x : Fin k → M) :
    Spec.map (CommRingCat.ofHom (pluckerChartHom R x :
        ChartAlgebra R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x) →+* ChartAlgebra R x)) ≫
      chartι R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x) =
    chartι R x ≫ pluckerHom R M k := by
  rw [← toSchemeHom_chartHomEquiv_id x, toSchemeHom_comp_pluckerHom,
    pluckerBaseChange_chartHomEquiv_id, ← toSchemeHom_chartHomEquiv_id, ← toSchemeHom_map,
    ← chartHomEquiv_comp, AlgHom.comp_id]

variable (R) in
/-- {name}`Spec` of the Plücker map on charts is a closed immersion. -/
theorem isClosedImmersion_specMap_pluckerChartHom (x : Fin k → M) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (pluckerChartHom R x :
      ChartAlgebra R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x) →+* ChartAlgebra R x))) :=
  IsClosedImmersion.spec_of_surjective _ (pluckerChartHom_surjective R x)

/-! ### The Plücker morphism is a closed immersion -/

/-- *The preimage of a Plücker chart.* The preimage under {name}`pluckerHom` of the chart of
$`G(1, \bigwedge^k M)` at the wedge $`x_1 \land \cdots \land x_k` is the chart of $`G(k, M)` at
{lean}`x`. -/
theorem pluckerHom_preimage_opensRange_chartι (x : Fin k → M) :
    pluckerHom R M k ⁻¹ᵁ (chartι R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x)).opensRange =
      (chartι R x).opensRange := by
  ext z
  obtain ⟨K, _, _, N, p, rfl⟩ := exists_toSchemeHom_apply_eq R M k z
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    toSchemeHom_comp_pluckerHom, toSchemeHom_apply_mem_opensRange_chartι_iff,
    toSchemeHom_apply_mem_opensRange_chartι_iff]
  exact pluckerBaseChange_mem_chart_iff N x

variable (R M k) in
/-- *The Plücker charts cover $`G(1, \bigwedge^k M)`.* The charts of $`G(1, \bigwedge^k M)` at the
wedges $`x_1 \land \cdots \land x_k`, $`x \colon \operatorname{Fin}(k) \to M`, cover it, since these
wedges span $`\bigwedge^k M`. -/
theorem iSup_opensRange_chartι_ιMulti :
    ⨆ x : Fin k → M, (chartι R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x)).opensRange = ⊤ := by
  refine eq_top_iff.2 <| (iSup_opensRange_chartι_comp_eq_top (k := 1) _
    (exteriorPower.ιMulti_span R k M)).ge.trans <| iSup_le fun y ↦ le_iSup_of_le (y 0) ?_
  -- a family indexed by `Fin 1` is constant
  rw [show exteriorPower.ιMulti R k ∘ y = fun _ ↦ exteriorPower.ιMulti R k (y 0) from
    funext fun j ↦ by rw [Function.comp_apply, Subsingleton.elim j 0]]

/-- *The Plücker map on charts is the base change of the Plücker morphism along the chart at
$`x_1 \land \cdots \land x_k`.* The square formed by {name}`Spec` of {lean}`pluckerChartHom R x`,
the charts at {lean}`x` and at $`x_1 \land \cdots \land x_k`, and {name}`pluckerHom` is a pullback
square: the restriction of {name}`pluckerHom` over the chart at $`x_1 \land \cdots \land x_k` is
{name}`Spec` of {lean}`pluckerChartHom R x`. -/
theorem isPullback_pluckerHom_chartι (x : Fin k → M) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (pluckerChartHom R x :
        ChartAlgebra R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x) →+* ChartAlgebra R x)))
      (chartι R x) (chartι R (fun _ : Fin 1 ↦ exteriorPower.ιMulti R k x)) (pluckerHom R M k) :=
  IsOpenImmersion.isPullback _ _ _ _ (specMap_pluckerChartHom_chartι R x).symm
    (pluckerHom_preimage_opensRange_chartι x)

variable (R M k) in
/-- *The Plücker morphism is a closed immersion.* For every module {lean}`M` over {lean}`R`, the
Plücker morphism $`G(k, M) \to G(1, \bigwedge^k M)` is a closed immersion: over the chart of
$`G(1, \bigwedge^k M)` at $`x_1 \land \cdots \land x_k` it is {name}`Spec` of the surjection
$`\operatorname{pluckerChartHom}(R, x)`, and these charts cover $`G(1, \bigwedge^k M)`. -/
instance isClosedImmersion_pluckerHom : IsClosedImmersion (pluckerHom R M k) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ (iSup_opensRange_chartι_ιMulti R M k)
    fun x ↦ ?_
  have h := (isPullback_pluckerHom_chartι (R := R) x).flip
  have := isClosedImmersion_specMap_pluckerChartHom R x
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictOpensRange _ _)).2 ?_
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk h.isoPullback (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact h.isoPullback_hom_snd))).1 this

end Module.Grassmannian
