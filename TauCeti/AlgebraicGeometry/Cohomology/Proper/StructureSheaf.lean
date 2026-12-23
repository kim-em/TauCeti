/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# $`f_* \mathcal{O}_X = \mathcal{O}_S` for proper flat families with geometrically reduced connected
fibres

Let $`f : X \longrightarrow S` be proper and flat, with geometrically reduced and geometrically
connected fibres, over a locally Noetherian scheme $`S`. This file proves that
$`f_* \mathcal{O}_X = \mathcal{O}_S`: every map
$`\operatorname{app}(f, V) : \Gamma(S, V) \longrightarrow \Gamma(X, f^{-1} V)` is an isomorphism, in
the namespace {name}`AlgebraicGeometry.Scheme.Hom`
({forward (full := AlgebraicGeometry.Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected)}`isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`).
Over a field this is the statement that such a scheme has only constant global functions
({name}`AlgebraicGeometry.Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected`);
here the base may have positive dimension and need not be reduced. Geometrically integral fibres are
a special case, which covers abelian schemes and the families of the seesaw principle.

Over an affine base $`\operatorname{Spec} R`, the statement is that
$`R \longrightarrow \Gamma(X, \mathcal{O}_X)` is bijective, in the namespace
{name}`AlgebraicGeometry.Scheme`
({forward (full := AlgebraicGeometry.Scheme.baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected)}`baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected`).
Each fibre $`X_p` over a prime $`p` has only constant global functions, so $`H^0(X_p, \mathcal{O})`
is the line spanned by the restriction of the unit section of $`\mathcal{O}_X`, and the base change
map $`\kappa(p) \otimes_R H^0(X, \mathcal{O}_X) \longrightarrow H^0(X_p, \mathcal{O})` is surjective
({forward (full := AlgebraicGeometry.Scheme.surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected)}`surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected`,
which only needs $`X` to be universally closed over $`R`). By cohomology and base change in degree
zero ({name}`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_forall_surjective`,
{name}`TauCeti.AlgebraicGeometry.projective_cohomology_zero_of_forall_surjective`), the base change
map is then bijective along every ring map $`R \to R'`, and $`\Gamma(X, \mathcal{O}_X)` is a finite
projective $`R`-module whose rank at $`p` is $`\dim_{\kappa(p)} H^0(X_p, \mathcal{O}) = 1`. A finite
flat $`R`-algebra of constant rank one is $`R` itself
({name}`Module.algebraMap_bijective_of_rankAtStalk`). The general case is glued from affine opens of
$`S` by
{name (full := AlgebraicGeometry.Scheme.Hom.isIso_app_of_isBasis)}`Scheme.Hom.isIso_app_of_isBasis`.

## References

* D. Mumford, _Abelian Varieties_, §5, Corollary 2, and §6, the rigidity lemma over a base.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem III.12.11.
-/

public section

open CategoryTheory Limits Module Opposite

universe u

namespace AlgebraicGeometry.Scheme

open Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

variable {R X} in
/-- The fibre $`X \times_R \kappa(p)` of {lean}`X` over a prime {lean}`p`, as a scheme over
$`\operatorname{Spec} \kappa(p)`, inherits every property of morphisms stable under base change from
{lean}`X ↘ Spec (.of R)`. The structure morphism of the {name}`Over` instance on the pullback is by
definition the second projection {name}`pullback.snd`, which is the base change of
{lean}`X ↘ Spec (.of R)`. -/
private lemma fiber_over_of_isStableUnderBaseChange (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (h : P (X ↘ Spec (.of R))) (p : PrimeSpectrum R) :
    P (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ↘
        Spec (.of p.asIdeal.ResidueField)) :=
  P.pullback_snd _ _ h

/-- The fibre over any prime of a universally closed family with geometrically connected fibres
is connected. -/
private lemma connectedSpace_fiber [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyConnected (X ↘ Spec (.of R))] (p : PrimeSpectrum R) :
    ConnectedSpace (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) : Scheme.{u}) := by
  have := fiber_over_of_isStableUnderBaseChange @UniversallyClosed ‹_› p
  have := fiber_over_of_isStableUnderBaseChange @GeometricallyConnected ‹_› p
  exact GeometricallyConnected.connectedSpace_of_subsingleton
    (_ ↘ Spec (.of p.asIdeal.ResidueField))

/-- The structure sheaf of each fibre of a universally closed family with geometrically reduced
and geometrically connected fibres has a one-dimensional space of global sections. -/
private lemma finrank_cohomology_zero_trivial_fiber [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    (p : PrimeSpectrum R) :
    finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
          (InvertibleSheaf.trivial X).obj) 0) = 1 := by
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := pullback f b
  have : UniversallyClosed (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @UniversallyClosed ‹_› p
  have : GeometricallyReduced (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @GeometricallyReduced ‹_› p
  have : GeometricallyConnected (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @GeometricallyConnected ‹_› p
  have : ConnectedSpace F := connectedSpace_fiber R X p
  rw [finrank_cohomology_congr K (InvertibleSheaf.pullbackTrivialObjIso (pullback.fst f b)) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_surjective K
    (F.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      K).surjective

/-- *Surjectivity of base change for global functions.* For a universally closed scheme {lean}`X`
over {lean}`R` with geometrically reduced and geometrically connected fibres, for instance a proper
one, the base change map
$`\kappa(p) \otimes_R H^0(X, \mathcal{O}_X) \longrightarrow H^0(X_p, \mathcal{O})` to the fibre over
any prime {lean}`p` is surjective: its target is one-dimensional and contains the restriction of the
unit section, which vanishes nowhere. -/
theorem
    surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected
    [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    (p : PrimeSpectrum R) :
    Function.Surjective (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
      (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (InvertibleSheaf.trivial X).obj 0) := by
  have := connectedSpace_fiber R X p
  obtain ⟨t, ht⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top
    (InvertibleSheaf.trivial X)).1
    LineBundleClass.mk_trivial
  -- The pullback of the nowhere vanishing section `t` vanishes nowhere on the nonempty fibre.
  have hne := (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
    (algebraMap R p.asIdeal.ResidueField)))).pullbackSections_ne_zero_of_nonvanishingLocus_eq_top ht
  refine surjective_of_ne_zero_of_finrank_eq_one (finrank_cohomology_zero_trivial_fiber R X p)
    fun hz ↦ hne ?_
  let x := (cohomologyZeroEquiv (InvertibleSheaf.trivial X).obj).symm t
  have h₁ := (cohomologyBaseChange_tmul _ _ 0 1 x).symm.trans (LinearMap.congr_fun hz (1 ⊗ₜ x))
  rw [one_smul, LinearMap.zero_apply] at h₁
  have h₂ := congrArg (cohomologyZeroEquiv _) h₁
  rw [Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, AddEquiv.apply_symm_apply,
    map_zero] at h₂
  exact h₂

/-- *Global functions on a proper flat family over a Noetherian ring.* Let {lean}`R` be a Noetherian
ring and {lean}`X` a proper flat scheme over {lean}`R` with geometrically reduced and geometrically
connected fibres. Then $`R \longrightarrow \Gamma(X, \mathcal{O}_X)` is bijective. -/
theorem
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))] :
    Function.Bijective (baseRingToGlobalSections R X) := by
  let L := InvertibleSheaf.trivial X
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have hflat (x : X) : Module.Flat R (L.obj.presheaf.stalk x) := L.obj.flat_stalk_over_base R x
  have hfin (n : ℕ) : Module.Finite R (Cohomology L.obj n) := finite_cohomology_of_isProper R _ n
  have hsurj (I : Ideal R) [I.IsMaximal] :=
    surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected
      R X ⟨I, inferInstance⟩
  have := projective_cohomology_zero_of_forall_surjective L.obj hflat hfin hsurj
  -- Transport finiteness, flatness and the rank from `H⁰(X, 𝒪_X)` to the `R`-algebra `Γ(X, ⊤)`.
  let _ : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let e := trivialCohomologyZeroBaseLinearEquiv R X
  have := hfin 0
  have : Module.Finite R Γ(X, ⊤) := Module.Finite.equiv e
  have : Module.Flat R Γ(X, ⊤) := Module.Flat.of_linearEquiv e.symm
  have hr : rankAtStalk (R := R) Γ(X, ⊤) = 1 := by
    ext p
    let eₚ := LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_of_forall_surjective
      L.obj hflat hfin hsurj (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))))
    rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_eq, Pi.one_apply]
    exact eₚ.finrank_eq.trans (finrank_cohomology_zero_trivial_fiber R X p)
  have h := Module.algebraMap_bijective_of_rankAtStalk hr
  rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
    CommRingCat.hom_ofHom] at h

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Modules

/-- *$`f_* \mathcal{O}_X = \mathcal{O}_S`.* Let $`f : X \longrightarrow S` be a proper flat morphism
with geometrically reduced and geometrically connected fibres over a locally Noetherian scheme. Then
$`\operatorname{app}(f, V) : \Gamma(S, V) \longrightarrow \Gamma(X, f^{-1} V)` is an isomorphism for
every open {lean}`V` of {lean}`S`. -/
theorem isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    (V : S.Opens) : IsIso (f.app V) := by
  refine f.isIso_app_of_isBasis (B := fun U : S.affineOpens ↦ (U : S.Opens))
    (by simpa using S.isBasis_affineOpens) (fun ⟨U, hU⟩ ↦ ?_) V
  -- Over the affine open `U ≅ Spec Γ(S, U)`, apply the affine case to `f⁻¹ U`.
  let W := f ⁻¹ᵁ U
  let A := Γ(S, U)
  let : W.toScheme.Over (Spec (.of A)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  -- `W ⟶ Spec A` is the restriction `f ∣_ U` followed by an isomorphism.
  have hP (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P (f ∣_ U)) :
      P (W.toScheme ↘ Spec (.of A)) := by
    -- The structure morphism of the local `Over` instance is this composite by definition.
    change P (f.resLE U W le_rfl ≫ hU.isoSpec.hom)
    rw [resLE_eq_morphismRestrict f, P.cancel_right_of_respectsIso]
    exact h
  have : IsProper (W.toScheme ↘ Spec (.of A)) := hP @IsProper inferInstance
  have : Flat (W.toScheme ↘ Spec (.of A)) := hP @Flat inferInstance
  -- Instance search does not find `RespectsIso` from stability under base change for these two.
  have : GeometricallyReduced (W.toScheme ↘ Spec (.of A)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyReduced)
    hP _ inferInstance
  have : GeometricallyConnected (W.toScheme ↘ Spec (.of A)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
    hP _ inferInstance
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hb :=
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
      A W
  have he : baseRingToGlobalSections A W = (f.app U ≫ W.topIso.inv).hom :=
    RingHom.ext (f.baseRingToGlobalSections_preimage hU)
  rw [he, CommRingCat.hom_comp] at hb
  have : IsIso (f.app U ≫ W.topIso.inv) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact IsIso.of_isIso_comp_right _ W.topIso.inv

end AlgebraicGeometry.Scheme.Hom
