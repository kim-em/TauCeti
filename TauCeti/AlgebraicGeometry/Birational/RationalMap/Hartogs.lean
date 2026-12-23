/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.Algebra.Ring.Hom
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Spectrum.Prime.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational maps into affine schemes from normal schemes

A rational map $`f \colon X \dashrightarrow Y` from an integral scheme into an affine scheme $`Y` is
determined by the ring homomorphism $`\Gamma(Y, \top) \to K(X)` of its morphism
$`\operatorname{Spec} K(X) \longrightarrow Y` at the generic point, and $`f` is defined on every
nonempty open $`U` on which this homomorphism takes values in $`\Gamma(X, U)`
({forward}`AlgebraicGeometry.Scheme.RationalMap.le_domain_of_forall_exists_germToFunctionField_eq`).
When $`Y` is locally of finite type over a separated base $`S` and $`f` is an $`S`-rational map,
$`f` is defined at a point $`x` exactly when this homomorphism lands in the local ring
$`\mathcal{O}_{X,x}` ({forward}`AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`):
the morphism $`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow Y` it then defines spreads out
to a neighbourhood of $`x`.

Combined with the algebraic Hartogs principle
$`\mathcal{O}_{X,x} = \bigcap_{\operatorname{ht} P = 1} (\mathcal{O}_{X,x})_P` at points with
integrally closed local rings
({name}`TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint`),
this shows that the indeterminacy locus of a rational map from a locally Noetherian normal integral
scheme into an arbitrary affine scheme has pure codimension one: a point outside the domain of
definition is a specialization of a codimension-one point outside it
({forward}`AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain`).
Near a point, only finitely many codimension-one points lie outside the domain of definition. If the
map is defined at every codimension-one generization of the point, none of these specializes to it,
so removing their closures leaves a neighbourhood on which the homomorphism takes values in the
sections. In particular such a rational map which is defined at every codimension-one point is
defined everywhere
({forward}`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`).

This is the affine input of Weil's extension theorem for rational maps into group schemes, which
applies it to the rational difference map $`(x, y) \mapsto f(x) f(y)^{-1}` near the identity.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.exists_algebraMap_stalk_eq_of_mem_domain`: at a
  point of the domain of definition, the homomorphism $`\Gamma(Y, \top) \to K(X)` of a rational map
  lands in the local ring.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.le_domain_of_forall_exists_germToFunctionField_eq`:
  a rational map into an affine scheme is defined on every nonempty open over which its homomorphism
  $`\Gamma(Y, \top) \to K(X)` takes values in the sections.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.mem_domain_iff_of_isAffine`: for an $`S`-rational
  map into an affine scheme locally of finite type over a separated $`S`, the domain of definition
  consists of the points at whose local rings the homomorphism $`\Gamma(Y, \top) \to K(X)` takes
  values.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.mem_domain_of_forall_codimensionOnePoint`: at a
  point with a neighbourhood of integrally closed local rings, a rational map into an affine scheme
  is defined as soon as it is defined at the codimension-one generizations of the point.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.exists_codimensionOnePoint_specializes_notMem_domain`
  and {forward}`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_forall_codimensionOnePoint`:
  on a normal scheme, the indeterminacy locus of a rational map into an affine scheme has pure
  codimension one.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Section 4.4, Theorem 1 and its proof.
* J. S. Milne, _Abelian Varieties_ (2008), Lemma 3.3 and Theorem 3.1.
* The Stacks Project, Lemma 10.157.6 (Tag 031T).
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (CodimensionOnePoint IsNormalScheme)
open TauCeti.AlgebraicGeometry.Scheme (exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint)

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-- At a point {lean}`y` of the domain of definition of a rational map {lean}`f : X ⤏ Y`, the ring
homomorphism $`\Gamma(Y, \top) \to K(X)` of the morphism
$`\operatorname{Spec} K(X) \longrightarrow Y` of {lean}`f` takes values in the local ring
$`\mathcal{O}_{X,y}`. -/
theorem RationalMap.exists_algebraMap_stalk_eq_of_mem_domain [IrreducibleSpace X] (f : X ⤏ Y)
    {y : X} (hy : y ∈ f.domain) (b : Γ(Y, ⊤)) :
    ∃ c : X.presheaf.stalk y, algebraMap (X.presheaf.stalk y) X.functionField c =
      (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b := by
  obtain ⟨g, hgy, rfl⟩ := RationalMap.mem_domain.mp hy
  refine ⟨((g.fromSpecStalkOfMem hgy).appTop ≫ (ΓSpecIso _).hom) b, ?_⟩
  rw [fromFunctionField_toRationalMap, ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem hgy,
    Hom.comp_appTop, Category.assoc, ΓSpecIso_naturality, ← Category.assoc,
    RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.comp_apply]

variable [IsIntegral X] [IsAffine Y]

/-- If the ring homomorphism $`\Gamma(Y, \top) \to K(X)` of a rational map into an affine scheme
takes values in the range of an injective ring homomorphism $`\iota : R \longrightarrow K(X)`, it
lifts to $`\psi : \Gamma(Y, \top) \longrightarrow R`, and the morphism {lean}`Spec R ⟶ Y` of
$`\psi`, precomposed with $`\operatorname{Spec} \iota`, is the morphism of the rational map at the
generic point. -/
private theorem exists_SpecMap_comp_eq (f : X ⤏ Y) {R : CommRingCat.{u}}
    (ι : R ⟶ X.functionField) (hι : Function.Injective ι)
    (h : ∀ b : Γ(Y, ⊤), ∃ c : R, ι c = (f.fromFunctionField.appTop ≫ (ΓSpecIso _).hom) b) :
    ∃ ψ : Γ(Y, ⊤) ⟶ R, Spec.map ι ≫ Spec.map ψ ≫ Y.isoSpec.inv = f.fromFunctionField := by
  -- Lift the homomorphism `Γ(Y, ⊤) → K(X)` along the injective map `ι`.
  let ψ := CommRingCat.ofHom (RingHom.codRestrictOfInjective _ ι.hom hι h)
  have hψ : ψ ≫ ι = f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom := by
    ext b
    exact RingHom.codRestrictOfInjective_comp_apply _ ι.hom hι h b
  -- A morphism `Spec K(X) ⟶ Y` into an affine scheme is `Spec` of its map on global sections.
  have key : Spec.map (ΓSpecIso X.functionField).hom ≫ Spec.map f.fromFunctionField.appTop ≫
      Y.isoSpec.inv = f.fromFunctionField := by
    rw [SpecMap_ΓSpecIso_hom]
    exact toSpecΓ_SpecMap_appTop_isoSpec_inv f.fromFunctionField
  refine ⟨ψ, ?_⟩
  conv_rhs => rw [← key]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hψ]

/-- *Rational maps into affine schemes are defined where their coordinates are regular.* Let
{lean}`U` be a nonempty open subset of an integral scheme {lean}`X` and {lean}`Y` an affine scheme.
If the ring homomorphism $`\Gamma(Y, \top) \to K(X)` of the morphism
$`\operatorname{Spec} K(X) \longrightarrow Y` of a rational map {lean}`f : X ⤏ Y` takes values in
the sections $`\Gamma(X, U)`, then {lean}`f` is defined on {lean}`U`. -/
theorem RationalMap.le_domain_of_forall_exists_germToFunctionField_eq (f : X ⤏ Y) (U : X.Opens)
    [Nonempty U] (h : ∀ b : Γ(Y, ⊤), ∃ a : Γ(X, U),
      X.germToFunctionField U a = (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b) :
    U ≤ f.domain := by
  obtain ⟨ψ, hψ⟩ := exists_SpecMap_comp_eq f _ (X.germToFunctionField_injective U) h
  -- The morphism `U ⟶ Spec Γ(X, U) ⟶ Y` of `ψ` is a partial map which represents `f`.
  let g : X.PartialMap Y :=
    ⟨U, U.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›), U.toSpecΓ ≫ Spec.map ψ ≫ Y.isoSpec.inv⟩
  refine fun x hx ↦
    RationalMap.mem_domain.mpr ⟨g, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [fromFunctionField_toRationalMap]
  exact (Opens.fromSpecStalkOfMem_toSpecΓ_assoc _ _ _ _).trans hψ

section Relative

variable (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [S.IsSeparated]

include sX sY in
/-- *Rational maps into affine schemes are defined where their coordinates are regular.* Let
{lean}`X` be an integral {lean}`S`-scheme and {lean}`Y` an affine scheme locally of finite type over
a separated {lean}`S`. An {lean}`S`-rational map {lean}`f : X ⤏ Y` is defined at a point {lean}`x`
exactly when the ring homomorphism $`\Gamma(Y, \top) \to K(X)` of its morphism
$`\operatorname{Spec} K(X) \longrightarrow Y` takes values in the local ring $`\mathcal{O}_{X,x}`.
-/
theorem RationalMap.mem_domain_iff_of_isAffine (f : X ⤏ Y) [f.IsOver sX sY] {x : X} :
    x ∈ f.domain ↔ ∀ b : Γ(Y, ⊤), ∃ c : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField c =
        (f.fromFunctionField.appTop ≫ (ΓSpecIso X.functionField).hom) b := by
  refine ⟨fun hx ↦ f.exists_algebraMap_stalk_eq_of_mem_domain hx, fun h ↦ ?_⟩
  -- The map `𝒪_{X,x} → K(X)` is `algebraMap`, the injective localization map.
  let ι := X.presheaf.stalkSpecializes (genericPoint_specializes x)
  have hιalg : algebraMap (X.presheaf.stalk x) X.functionField = ι.hom :=
    RingHom.algebraMap_toAlgebra _
  have hι : Function.Injective ι.hom :=
    hιalg ▸ IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  -- Lift the homomorphism `Γ(Y, ⊤) → K(X)` to `𝒪_{X,x}` along `ι`.
  obtain ⟨ψ, hgen⟩ := exists_SpecMap_comp_eq f ι hι (by simpa only [hιalg] using h)
  -- The morphism `Spec 𝒪_{X,x} ⟶ Y` of `ψ` is over `S`, as it is so at the generic point.
  have hover : (Spec.map ψ ≫ Y.isoSpec.inv) ≫ sY = X.fromSpecStalk x ≫ sX := by
    have : IsDominant (Spec.map ι) := ⟨RingHom.denseRange_comap_of_injective _ hι⟩
    refine ext_of_isDominant (Spec.map ι) ?_
    calc Spec.map ι ≫ (Spec.map ψ ≫ Y.isoSpec.inv) ≫ sY = f.fromFunctionField ≫ sY := by
          rw [← hgen]; simp only [Category.assoc]
      _ = X.fromSpecStalk (genericPoint X) ≫ sX := f.fromFunctionField_comp_over sX sY
      _ = Spec.map ι ≫ X.fromSpecStalk x ≫ sX :=
          (SpecMap_stalkSpecializes_fromSpecStalk_assoc _ _).symm
  -- It spreads out to a partial map defined at `x` which represents `f`.
  let g := PartialMap.ofFromSpecStalk sX sY _ hover
  have hx : x ∈ g.domain := PartialMap.mem_domain_ofFromSpecStalk sX sY _ hover
  refine RationalMap.mem_domain.mpr ⟨g, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [fromFunctionField_toRationalMap, ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem hx,
    PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, hgen]

end Relative

variable [IsLocallyNoetherian X]

/-- *Hartogs' principle for rational maps into affine schemes.* Let {lean}`X` be a locally
Noetherian integral scheme and {lean}`Y` an affine scheme. At a point {lean}`x` with an open
neighbourhood {lean}`U` at whose points the local rings are integrally closed, for instance any
point of a normal scheme, a rational map {lean}`f : X ⤏ Y` is defined as soon as it is defined at
every codimension-one generization of {lean}`x`. -/
theorem RationalMap.mem_domain_of_forall_codimensionOnePoint (f : X ⤏ Y) {U : X.Opens} {x : X}
    (hxU : x ∈ U) (hU : ∀ y ∈ U, IsIntegrallyClosed (X.presheaf.stalk y))
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → (y : X) ∈ f.domain) : x ∈ f.domain := by
  have : Nonempty f.domain := ⟨⟨_, f.dense_domain.nonempty.choose_spec⟩⟩
  -- On a neighbourhood `W` of `x`, `f` is defined at every codimension-one point.
  obtain ⟨W, hxW, hW⟩ := CodimensionOnePoint.exists_mem_forall_notMem_specializes f.domain x
  have hWf (y : CodimensionOnePoint X) (hy : (y : X) ∈ W) : (y : X) ∈ f.domain := by
    by_contra h
    exact h (hf y (hW y hy h))
  -- So by the algebraic Hartogs principle, `f` has regular coordinates on `W ⊓ U`.
  have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨x, hxW, hxU⟩⟩
  refine f.le_domain_of_forall_exists_germToFunctionField_eq (W ⊓ U) (fun b ↦
    TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun y hy ↦ ?_) ⟨hxW, hxU⟩
  have := hU y hy.2
  exact exists_algebraMap_stalk_eq_of_forall_codimensionOnePoint fun z hz ↦
    f.exists_algebraMap_stalk_eq_of_mem_domain (hWf z (hz.mem_open W.isOpen hy.1)) b

/-- *The indeterminacy locus of a rational map into an affine scheme has pure codimension one.* Let
{lean}`X` be a locally Noetherian integral scheme and {lean}`Y` an affine scheme. If a rational map
{lean}`f : X ⤏ Y` is not defined at a point {lean}`x` with an open neighbourhood {lean}`U` at whose
points the local rings are integrally closed, then it is not defined at some codimension-one
generization of {lean}`x`. -/
theorem RationalMap.exists_codimensionOnePoint_specializes_notMem_domain (f : X ⤏ Y)
    {U : X.Opens} {x : X} (hxU : x ∈ U) (hU : ∀ y ∈ U, IsIntegrallyClosed (X.presheaf.stalk y))
    (hx : x ∉ f.domain) : ∃ y : CodimensionOnePoint X, (y : X) ⤳ x ∧ (y : X) ∉ f.domain := by
  by_contra! h
  exact hx (f.mem_domain_of_forall_codimensionOnePoint hxU hU h)

/-- *Rational maps from normal schemes into affine schemes defined in codimension one are defined
everywhere.* Let {lean}`X` be a locally Noetherian normal integral scheme and {lean}`Y` an affine
scheme. A rational map {lean}`f : X ⤏ Y` which is defined at every codimension-one point of
{lean}`X` is defined everywhere. -/
theorem RationalMap.domain_eq_top_of_forall_codimensionOnePoint [IsNormalScheme X] (f : X ⤏ Y)
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ f.domain) : f.domain = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ f.mem_domain_of_forall_codimensionOnePoint (U := ⊤) trivial
    (fun _ _ ↦ inferInstance) fun y _ ↦ hf y

end AlgebraicGeometry.Scheme
