/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebra evaluation morphisms into affine space

For a commutative ring $`R`, an $`R`-algebra $`A`, and a coordinate family $`x : n \to A`,
{forward}`AlgebraicGeometry.AffineSpace.homOfAlgebra` applied to $`R` and $`x` is the canonical
$`\operatorname{Spec} R`-morphism
$`\operatorname{Spec} A \longrightarrow \mathbb{A}(n; \operatorname{Spec} R)` corresponding to
polynomial evaluation {name}`MvPolynomial.aeval` at $`x`.

* {forward (full := AlgebraicGeometry.AffineSpace.exists_eq_isoSpec_hom_comp_homOfAlgebra)}`exists_eq_isoSpec_hom_comp_homOfAlgebra`:
  any morphism $`Z \longrightarrow \mathbb{A}(n; \operatorname{Spec} R)` from an affine scheme $`Z`
  factors as $`\operatorname{homOfAlgebra}(R, x) \circ \operatorname{isoSpec}(Z)` for an induced
  $`R`-algebra structure on $`\Gamma(Z, \top)`.
* {forward (full := AlgebraicGeometry.AffineSpace.isClosedImmersion_homOfAlgebra_iff)}`isClosedImmersion_homOfAlgebra_iff`:
  {forward}`AlgebraicGeometry.AffineSpace.homOfAlgebra` for $`R` and $`x` is a closed immersion if
  and only if $`x` generates $`A` as an $`R`-algebra
  ($`\operatorname{adjoin}_R(\operatorname{range}(x)) = \top`).
* {forward (full := AlgebraicGeometry.AffineSpace.isFinite_homOfAlgebra_iff)}`isFinite_homOfAlgebra_iff`:
  {forward}`AlgebraicGeometry.AffineSpace.homOfAlgebra` for $`R` and $`y` is a finite morphism of
  schemes if and only if {name}`MvPolynomial.aeval` at $`y` is module-finite.
* {forward (full := AlgebraicGeometry.AffineSpace.surjective_homOfAlgebra)}`surjective_homOfAlgebra`:
  {forward}`AlgebraicGeometry.AffineSpace.homOfAlgebra` for $`R` and $`y` is surjective when $`y` is
  algebraically independent over $`R` and makes $`A` integral over
  $`\operatorname{MvPolynomial}(n, R)`.

The affine space $`\mathbb{A}(\sigma; \operatorname{Spec} R)` is identified over
$`\operatorname{Spec} R` with the spectrum of the multivariate polynomial algebra on $`\sigma`. The
corresponding isomorphisms compute coordinate sections as polynomial variables, also after
evaluation along an algebra map.

## Main declarations

* {forward}`TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec`: this isomorphism over
  $`\operatorname{Spec} R`, with its underlying scheme maps given by
  {forward}`TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec_hom_left` and
  {forward}`TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec_inv_left`.
* {forward}`AlgebraicGeometry.AffineSpace.specMvPolynomialIsoAffineSpaceULift`: the isomorphism over
  $`\operatorname{Spec} R` for a variable type lifted into the scheme universe.
* {forward}`AlgebraicGeometry.AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord`:
  the coordinate formula for the lifted spectrum comparison.
* {forward}`AlgebraicGeometry.AffineSpace.homOfVector_appLE_coord`: the coordinate equation for
  {forward_lean (ns := AlgebraicGeometry.AffineSpace)}`homOfVector` on restrictions to arbitrary
  opens.
* {forward}`AlgebraicGeometry.AffineSpace.homOfVector_inj` and
  {forward}`AlgebraicGeometry.AffineSpace.specMap_comp_homOfVector`: a morphism
  {forward_lean (ns := AlgebraicGeometry.AffineSpace)}`homOfVector f v` determines $`f` and $`v`,
  and {forward_lean (ns := AlgebraicGeometry.AffineSpace)}`Spec.map ψ` acts on ring-valued points of
  affine space through $`\psi` on the coordinates.
* {forward}`AlgebraicGeometry.AffineSpace.homOfAlgebra`: the evaluation morphism
  $`\operatorname{Spec} A \longrightarrow \mathbb{A}(n; \operatorname{Spec} R)` attached to a
  coordinate tuple $`x : n \to A`.
-/

public section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineSpace

universe u

noncomputable section

/-- Restricting the coordinates before pulling them back along {name}`homOfVector` gives the
corresponding restricted entries of the coordinate family. -/
@[simp]
lemma homOfVector_appLE_coord {X S : Scheme.{u}} {ι : Type u}
    (f : X ⟶ S) (v : ι → Γ(X, ⊤)) (W : 𝔸(ι; S).Opens) (U : X.Opens)
    (e : U ≤ AffineSpace.homOfVector f v ⁻¹ᵁ W) (i : ι) :
    (AffineSpace.homOfVector f v).appLE W U e
      (𝔸(ι; S).presheaf.map (homOfLE le_top).op (AffineSpace.coord S i)) =
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (v i) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact congrArg (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)
    (homOfVector_appTop_coord f v i)

/-- Two morphisms to affine space given by a base morphism and coordinates are equal exactly when
the base morphisms and the coordinates are equal. -/
@[simp]
lemma homOfVector_inj {X S : Scheme.{u}} {ι : Type u} {f g : X ⟶ S}
    {v w : ι → Γ(X, ⊤)} : homOfVector f v = homOfVector g w ↔ f = g ∧ v = w := by
  refine ⟨fun h ↦ ⟨by simpa using congr($h ≫ 𝔸(ι; S) ↘ S), funext fun i ↦ ?_⟩, ?_⟩
  · simpa using congr(($h).appTop (coord S i))
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The image under {lean}`Spec.map ψ` of the ring-valued point of affine space over {lean}`t` with
coordinates {lean}`c` is the point over {lean}`Spec.map ψ ≫ t` with coordinates $`\psi \circ c`. -/
lemma specMap_comp_homOfVector {S : Scheme.{u}} {ι : Type u} {C C' : CommRingCat.{u}}
    (ψ : C ⟶ C') (t : Spec C ⟶ S) (c : ι → C) :
    Spec.map ψ ≫ homOfVector t (fun i ↦ (Scheme.ΓSpecIso C).inv (c i)) =
      homOfVector (Spec.map ψ ≫ t) (fun i ↦ (Scheme.ΓSpecIso C').inv (ψ (c i))) := by
  rw [comp_homOfVector]
  congr 1
  funext i
  exact congr($(Scheme.ΓSpecIso_inv_naturality ψ) (c i)).symm

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {m n : Type u}

variable (R) in
/-- The $`\operatorname{Spec} R`-morphism {lean}`Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` corresponding to
the {lean}`R`-algebra evaluation homomorphism
{lean}`MvPolynomial.aeval x : MvPolynomial n R →ₐ[R] A`. -/
def homOfAlgebra (x : n → A) : Spec (.of A) ⟶ 𝔸(n; Spec (.of R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom) ≫
    (SpecIso n (.of R)).inv

/-- Explicit unfolding of {name}`homOfAlgebra` in terms of {name}`Spec.map` and {name}`SpecIso`. -/
lemma homOfAlgebra_def (x : n → A) :
    homOfAlgebra R x =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom) ≫
        (SpecIso n (.of R)).inv :=
  (rfl)

/-- Composing {lean}`homOfAlgebra R x` with {lean}`(SpecIso n (.of R)).hom` recovers
{lean}`Spec.map (CommRingCat.ofHom (aeval (R := R) x : MvPolynomial n R →+* A))`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_specIso_hom (x : n → A) :
    homOfAlgebra R x ≫ (SpecIso n (.of R)).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x : MvPolynomial n R →+* A)) := by
  simp [homOfAlgebra_def]

/-- {lean}`homOfAlgebra R x` lies over {lean}`Spec (.of R)` via
{lean}`Spec.map (CommRingCat.ofHom (algebraMap R A))`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_over (x : n → A) :
    homOfAlgebra R x ≫ 𝔸(n; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [homOfAlgebra_def, Category.assoc, SpecIso_inv_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp

/-- Pulling back the {lean}`i`-th coordinate of {lean}`𝔸(n; Spec (.of R))` along
{lean}`homOfAlgebra R x` gives the global section corresponding to {lean}`x i`. -/
@[simp]
lemma homOfAlgebra_appTop_coord (x : n → A) (i : n) :
    (homOfAlgebra R x).appTop (coord (Spec (.of R)) i) =
      (Scheme.ΓSpecIso (.of A)).inv (x i) := by
  rw [homOfAlgebra_def, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
    ConcreteCategory.hom_ofHom]
  simp

/-- {lean}`homOfAlgebra (n := n) (A := A) R` is injective in the coordinate tuple $`x : n \to A`. -/
@[simp]
lemma homOfAlgebra_inj {x y : n → A} :
    homOfAlgebra R x = homOfAlgebra R y ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa using congrArg (Scheme.ΓSpecIso (.of A)).hom
    (congrArg (fun f ↦ f.appTop (coord (Spec (.of R)) i)) h)

/-- Any morphism from an affine scheme {lean}`Z` to {lean}`𝔸(n; Spec (.of R))` factors as
$`\operatorname{homOfAlgebra}(R, x) \circ \operatorname{isoSpec}(Z)` for an induced
{lean}`R`-algebra structure on $`\Gamma(Z, \top)` and coordinate family
$`x : n \to \Gamma(Z, \top)`. -/
lemma exists_eq_isoSpec_hom_comp_homOfAlgebra {Z : Scheme.{u}} [IsAffine Z]
    (ι : Z ⟶ 𝔸(n; Spec (.of R))) :
    ∃ (_ : Algebra R Γ(Z, ⊤)) (x : n → Γ(Z, ⊤)), ι = Z.isoSpec.hom ≫ homOfAlgebra R x := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ ι ≫ (SpecIso n (.of R)).hom)
  let : Algebra R Γ(Z, ⊤) := (φ.hom.comp MvPolynomial.C).toAlgebra
  let x : n → Γ(Z, ⊤) := fun j ↦ φ.hom (MvPolynomial.X j)
  have haeval : (MvPolynomial.aeval (R := R) x).toRingHom = φ.hom := by
    refine MvPolynomial.ringHom_ext' ?_ fun j ↦ ?_
    · ext c
      simp [RingHom.algebraMap_toAlgebra]
    · simp [x]
  have hφ_eq : CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom = φ :=
    CommRingCat.hom_ext haeval
  refine ⟨this, x, ?_⟩
  rw [homOfAlgebra_def, hφ_eq, hφ]
  simp

/-- Evaluating at the standard indeterminates {name}`MvPolynomial.X` yields
{lean}`(SpecIso n (.of R)).inv`. -/
@[simp]
lemma homOfAlgebra_X :
    homOfAlgebra R (MvPolynomial.X : n → MvPolynomial n R) = (SpecIso n (.of R)).inv := by
  simp [homOfAlgebra_def, MvPolynomial.aeval_X_left]

/-- {lean}`homOfAlgebra R x` agrees with {name}`homOfVector` applied to the global sections
corresponding to {lean}`x`. -/
lemma homOfAlgebra_eq_homOfVector (x : n → A) :
    homOfAlgebra R x =
      homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        ((Scheme.ΓSpecIso (.of A)).inv ∘ x) := by
  refine hom_ext (by simp) fun i ↦ ?_
  simp

/-- Postcomposing {lean}`homOfAlgebra R x` with {lean}`reindex g (Spec (.of R))` reindexes the
coordinates {lean}`x` along {lean}`g`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_reindex (x : n → A) (g : m → n) :
    homOfAlgebra R x ≫ reindex g (Spec (.of R)) = homOfAlgebra R (x ∘ g) := by
  refine hom_ext (by simp) fun _ ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
    homOfAlgebra_appTop_coord, Function.comp_apply]

/-- Precomposing {lean}`homOfAlgebra R x` with {name}`Spec.map` of an {lean}`R`-algebra morphism
{lean}`f : A →ₐ[R] B` applies {lean}`f` to the coordinates {lean}`x`. -/
@[reassoc (attr := simp)]
lemma specMap_homOfAlgebra {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (x : n → A) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ homOfAlgebra R x =
      homOfAlgebra R (f ∘ x) := by
  simp only [homOfAlgebra_def, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.toRingHom_eq_coe, ← AlgHom.comp_toRingHom, MvPolynomial.comp_aeval, Function.comp_def]

/-- {lean}`homOfAlgebra R x : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is a closed immersion if and only
if {lean}`x` generates {lean}`A` as an {lean}`R`-algebra. -/
@[simp]
theorem isClosedImmersion_homOfAlgebra_iff {x : n → A} :
    IsClosedImmersion (homOfAlgebra R x) ↔ Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [homOfAlgebra_def, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
    (SpecIso n (.of R)).inv,
    IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd RingHom.surjective_respectsIso,
    CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.range_eq_top,
    ← Algebra.adjoin_range_eq_range_aeval]

/-- {lean}`homOfAlgebra R y : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is a finite morphism of schemes if
and only if {name}`MvPolynomial.aeval` at $`y` is module-finite. -/
@[simp]
theorem isFinite_homOfAlgebra_iff {y : n → A} :
    IsFinite (homOfAlgebra R y) ↔ (MvPolynomial.aeval (R := R) y).Finite := by
  rw [homOfAlgebra_def,
    MorphismProperty.cancel_right_of_respectsIso @IsFinite _ (SpecIso n (.of R)).inv,
    IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, ← AlgHom.Finite]

/-- If $`y : n \to A` is algebraically independent over {lean}`R` and makes {lean}`A` integral over
{lean}`MvPolynomial n R`, then {lean}`homOfAlgebra R y : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is
surjective. -/
theorem surjective_homOfAlgebra {y : n → A}
    (hind : AlgebraicIndependent R y)
    (hint : (MvPolynomial.aeval (R := R) y).toRingHom.IsIntegral) :
    Surjective (homOfAlgebra R y) := by
  have : Surjective (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) y).toRingHom)) := by
    rw [surjective_iff]
    -- `Spec_carrier` identifies the carrier of `Spec (.of _)` with `PrimeSpectrum _` (no carrier
    -- equivalence exists in `Mathlib.AlgebraicGeometry.Scheme`); `Spec.map_apply` and
    -- `CommRingCat.hom_ofHom` then identify the underlying map with `PrimeSpectrum.comap`.
    intro q
    obtain ⟨p, hp⟩ := hint.comap_surjective (algebraicIndependent_iff_injective_aeval.mp hind) q
    exact ⟨p, (Spec.map_apply (CommRingCat.ofHom (MvPolynomial.aeval (R := R) y).toRingHom) p).trans
      (by rwa [CommRingCat.hom_ofHom])⟩
  rw [homOfAlgebra_def]
  infer_instance

end

end AlgebraicGeometry.AffineSpace

namespace TauCeti.CommAlgCat

open _root_.AlgebraicGeometry _root_.TauCeti.AlgebraicGeometry Opposite

universe u

variable (R : Type u) [CommRing R] (σ : Type u)

/-- Affine space {forward_lean}`𝔸(σ; Spec R)` over $`\operatorname{Spec} R` is the relative spectrum
of the polynomial algebra $`R[X_i | i \in \sigma]`, by Mathlib's {name}`AffineSpace.SpecIso`. -/
noncomputable def affineSpaceAsOverIsoAlgSpec :
    (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R)) ≅
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (MvPolynomial σ R))) :=
  Over.isoMk (AffineSpace.SpecIso σ (CommRingCat.of R)) (by
    -- Move `SpecIso.inv` across the equation for its structure morphism.
    have h := AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of R)
    rw [Iso.inv_comp_eq] at h
    exact h.symm)

/-- The underlying scheme isomorphism of {name}`affineSpaceAsOverIsoAlgSpec` is
{name}`AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_hom_left :
    (affineSpaceAsOverIsoAlgSpec R σ).hom.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).hom :=
  (rfl)

/-- The underlying scheme morphism of the inverse of {name}`affineSpaceAsOverIsoAlgSpec` is the
inverse of {name}`AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_inv_left :
    (affineSpaceAsOverIsoAlgSpec R σ).inv.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).inv :=
  (rfl)

end TauCeti.CommAlgCat

namespace AlgebraicGeometry.AffineSpace

open TauCeti.CommAlgCat TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (ι : Type)

/-- The isomorphism over $`\operatorname{Spec} R` from {lean}`Spec (.of (MvPolynomial ι R))` to the
relative affine space {forward_lean}`𝔸(ULift.{u} ι; Spec R)` for an index type {lean}`ι : Type`
lifted into universe $`u`. -/
noncomputable def specMvPolynomialIsoAffineSpaceULift :
    Over.mk (Spec.algebraMap R (MvPolynomial ι R)) ≅
      𝔸(ULift.{u} ι; Spec (.of R)).asOver (Spec (.of R)) :=
  overSpecIsoOfAlgEquiv (MvPolynomial.renameEquiv R Equiv.ulift.symm) ≪≫
    (algSpecObjIsoOverMk (R := CommRingCat.of R)
      (.of R (MvPolynomial (ULift.{u} ι) R))).symm ≪≫
    (affineSpaceAsOverIsoAlgSpec R (ULift.{u} ι)).symm

/-- The spectrum comparison reindexes variables and then uses the affine-space coordinates. -/
theorem specMvPolynomialIsoAffineSpaceULift_hom_left :
    (specMvPolynomialIsoAffineSpaceULift R ι).hom.left =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι)).toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} ι) (.of R)).inv := by
  simp only [specMvPolynomialIsoAffineSpaceULift, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
    overSpecIsoOfAlgEquiv_hom_left, algSpecObjIsoOverMk_inv_left,
    affineSpaceAsOverIsoAlgSpec_inv_left, Over.mk_left]
  -- The middle comparison has identity underlying morphism.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The inverse comparison applies the affine-space spectrum map and forgets the lift on indices. -/
theorem specMvPolynomialIsoAffineSpaceULift_inv_left :
    (specMvPolynomialIsoAffineSpaceULift R ι).inv.left =
      (AffineSpace.SpecIso (ULift.{u} ι) (.of R)).hom ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.renameEquiv R (Equiv.ulift.symm : ι ≃ ULift.{u} ι)).toRingHom) := by
  simp only [specMvPolynomialIsoAffineSpaceULift, Iso.trans_inv, Iso.symm_inv, Over.comp_left,
    affineSpaceAsOverIsoAlgSpec_hom_left, algSpecObjIsoOverMk_hom_left,
    overSpecIsoOfAlgEquiv_inv_left, Over.mk_left, Category.assoc]
  exact congrArg ((AffineSpace.SpecIso (ULift.{u} ι) (.of R)).hom ≫ ·) (Category.id_comp _)

/-- A lifted coordinate pulls back to its corresponding polynomial variable. -/
@[simp↓]
theorem specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord (i : ι) :
    (specMvPolynomialIsoAffineSpaceULift R ι).hom.left.appTop
      (AffineSpace.coord (Spec (.of R)) (ULift.up i)) =
        (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i) := by
  rw [specMvPolynomialIsoAffineSpaceULift_hom_left, ← AffineSpace.homOfAlgebra_X]
  -- Reduce the two slice objects to schemes so the section-map composition law matches.
  change (Spec.map (CommRingCat.ofHom
    (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι)).toRingHom) ≫
      AffineSpace.homOfAlgebra R MvPolynomial.X).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfAlgebra_appTop_coord,
    Spec.map_appTop_ΓSpecIso_inv]
  simp [MvPolynomial.renameEquiv_apply]

end AlgebraicGeometry.AffineSpace
