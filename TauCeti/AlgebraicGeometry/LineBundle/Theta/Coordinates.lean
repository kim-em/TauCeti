/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.Analysis.Complex.AppellHumbert.Proportional
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta coordinates along a family of complex points

Let $`X` be a scheme, $`M` a sheaf of modules on $`X`, for instance a line bundle, with global
sections $`s(i)`, and let $`\varphi : V \to X(\mathbb{C})` be a family of complex points of $`X`
parametrized by a complex normed space $`V`. Let $`L` be a subgroup of $`V` and $`D` an
Appell–Humbert datum for $`L`. A family of vectors $`\theta : V \to \iota \to \mathbb{C}` is a
system of _theta coordinates of type $`D` along $`\varphi`_ for the sections $`s` if each
$`\theta_i` is a theta function for $`D` and, for every $`z`, the vector $`\theta z` is a vector of
homogeneous coordinates of the point $`\varphi z` for the sections $`s`
({forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates`).

For a line bundle $`M`, the function $`\theta_i` vanishes at $`z` exactly when the section $`s(i)`
vanishes at the point $`\varphi z`, and theta coordinates of sections without common zero have no
common zero. Two systems of theta coordinates along the same family, of any types, differ by a
nowhere vanishing function. The product of a system of theta coordinates of type $`D` with a nowhere
vanishing theta function of type $`D'` is a system of theta coordinates of type $`D' + D`. The
twisted translates by $`a` of theta coordinates are theta coordinates along
$`z \mapsto \varphi (z + a)`. Theta coordinates pass to pull-backs: along a continuous linear map
$`A` of the parameter spaces that maps the subgroup of the source into $`L`, with the pulled-back
type, and along a morphism of schemes with a lift to the sections.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates`:
  $`\operatorname{HasThetaCoordinates}(M, s, \varphi, D, \theta)` says that $`\theta` is a system of
  theta coordinates of type $`D` along $`\varphi` for the sections $`s` of $`M`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.hasThetaCoordinates_iff`: the definition, unfolded.
* {forward}`TauCeti.AlgebraicGeometry.hasThetaCoordinates_const`: homogeneous coordinates of a point
  are theta coordinates of the trivial type along the constant family.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero`: theta coordinates of
  sections without common zero have no common zero.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_nonvanishingLocus_eq_top_iff`:
  the point $`\varphi z` lies in the locus where $`s(i)` does not vanish exactly when
  $`\theta z i \ne 0`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_eq_mul`: two systems of theta
  coordinates along the same family differ by a nowhere vanishing function.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.of_forall_eq_mul`: theta functions that
  are nowhere vanishing multiples of theta coordinates along $`\varphi`, evaluated at $`g(w)`, are
  theta coordinates along $`\varphi \circ g`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.mul`: the product with a nowhere vanishing
  theta function of type $`D'` is a system of theta coordinates of type $`D' + D`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.twistedTranslate`: the twisted translates
  by $`a` of theta coordinates of type $`D` are theta coordinates along the translated family
  $`z \mapsto \varphi (z + a)`, of the type whose semicharacter is that of $`D` times
  $`\exp(2\pi i E(a, \cdot))`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_thetaSpace_sub_forall_eq_mul`:
  if the $`\theta_i` have no common zero, the function by which a second system $`\theta'` of type
  $`D'` differs from $`\theta` is a theta function of type $`D' - D`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_eq_mul_exp_mul`,
  with {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.riemannForm_eq` and
  {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.semichar_eq`: over a full lattice in a
  finite-dimensional space, the types of two such systems have the same Riemann form and the same
  semicharacter, and
  $`\theta'(z, i) = c \cdot \exp\big((\operatorname{form}_{D'}(z, z) - \operatorname{form}_{D}(z, z)) / 2\big) \cdot \theta(z, i)`
  for a constant $`c \ne 0`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.isPositive`: over a full lattice in a
  finite-dimensional space, if the points $`\varphi z` and $`\varphi a` have a common vector of
  homogeneous coordinates only for $`z \in a + L`, the Riemann form of the type is positive.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.of_isSectionLift`,
  {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_sections`: compatibility with a lift
  of a morphism of schemes, and with a reindexing of the sections, in particular with the choice of
  a subfamily.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorObj`,
  {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorPow`: the products
  $`\theta_i \cdot \theta'_j` of theta coordinates of types $`D` and $`D'` for sections of $`M` and
  of $`N` are theta coordinates of type $`D + D'` for the products of the sections, which are
  sections of $`M \otimes N`; the powers $`\theta_i^n` are theta coordinates of type $`n \cdot D`
  for the tensor powers of the sections.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.hasThetaCoordinates_comp_iff`, with
  {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_isSectionLift`: for a lift $`\Phi` of
  a morphism $`g : X' \longrightarrow X`, theta coordinates along a family of points of $`X'` for
  the sections $`\Phi(s(i))` are the same as theta coordinates along the image family of points of
  $`X` for the sections $`s(i)`.
* {forward}`CategoryTheory.Iso.hasThetaCoordinates_hom_app_iff`: for an isomorphism $`e : M \cong N`
  of sheaves of modules, theta coordinates for the sections $`e(s(i))` of $`N` are the same as theta
  coordinates for the sections $`s(i)` of $`M`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.pullback`,
  {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.pullback_of_isSectionLift`: for a
  continuous linear map $`A` from $`W` to $`V` over $`\mathbb{C}` that maps a subgroup $`K` of $`W`
  into $`L`, the functions $`\theta_i \circ A` are theta coordinates of type
  {name}`TauCeti.AppellHumbertData.pullback` of $`D` by $`A` and $`hA` along $`\varphi \circ A` for
  the same sections, and along a family of points of $`X'` that a morphism
  $`g : X' \longrightarrow X` maps to $`\varphi \circ A`, for the images of the sections under a
  lift of $`g`.

## References

* D. Mumford, _Abelian Varieties_, §3, for theta functions as homogeneous coordinates of the
  points of a complex torus in a projective embedding.
* Compare the source's definition of theta coordinates, its lemma on the existence of theta
  functions for sections and its lemma on the equality of Riemann forms for frames (the file
  Lib/Shimura/Uniformisation/HolomorphicFamilies, in the folder grh of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for theta coordinates of a linear system along a family of
  complex points and for the comparison of two systems of them.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X X' : Scheme.{0}} {ι ι' : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V}

/-- *Theta coordinates along a family of complex points.* For sections $`s(i)` of a sheaf of modules
{lean}`M` on {lean}`X`, a family {lean}`φ` of complex points of {lean}`X` parametrized by {lean}`V`,
and an Appell–Humbert datum {lean}`D` for a subgroup {lean}`L` of {lean}`V`: the functions
$`\theta_i` are theta functions for {lean}`D`, and for every $`z` the vector $`\theta z` is a vector
of homogeneous coordinates of the point $`\varphi z` for the sections {lean}`s`. -/
structure HasThetaCoordinates (M : X.Modules) (s : ι → Γ(M, ⊤)) (φ : V → (Spec (.of ℂ) ⟶ X))
    (D : AppellHumbertData L) (θ : V → ι → ℂ) : Prop where
  /-- Each coordinate is a theta function for the datum. -/
  mem_thetaSpace (i : ι) : (fun z ↦ θ z i) ∈ D.thetaSpace
  /-- At each parameter the coordinates are homogeneous coordinates of the point. -/
  isHomogeneousCoordinates (z : V) :
    (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i)

/-- The definition of theta coordinates, unfolded: each coordinate is a theta function for the
datum, and at each parameter the coordinates are homogeneous coordinates of the point. -/
theorem hasThetaCoordinates_iff {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
    {D : AppellHumbertData L} {θ : V → ι → ℂ} :
    HasThetaCoordinates M s φ D θ ↔ (∀ i, (fun z ↦ θ z i) ∈ D.thetaSpace) ∧
      ∀ z, (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i) :=
  ⟨fun h ↦ ⟨h.mem_thetaSpace, h.isHomogeneousCoordinates⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Homogeneous coordinates of a complex point are theta coordinates of the trivial type along
the constant family at that point. -/
theorem hasThetaCoordinates_const {M : X.Modules} {s : ι → Γ(M, ⊤)} {x : Spec (.of ℂ) ⟶ X}
    {v : ι → ℂ}
    (hv : x.IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (v i)) :
    HasThetaCoordinates M s (fun _ : V ↦ x) (0 : AppellHumbertData L) fun _ ↦ v where
  mem_thetaSpace i := (0 : AppellHumbertData L).mem_thetaSpace_iff.2
    ⟨differentiable_const _, fun l z ↦ by rw [AppellHumbertData.factor_zero, one_mul]⟩
  isHomogeneousCoordinates _ := hv

namespace HasThetaCoordinates

variable {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
  {D D' : AppellHumbertData L} {θ θ' : V → ι → ℂ}

/-- Theta coordinates are entire functions of the parameter. -/
theorem differentiable (h : HasThetaCoordinates M s φ D θ) (i : ι) :
    Differentiable ℂ fun z ↦ θ z i :=
  D.differentiable_of_mem_thetaSpace (h.mem_thetaSpace i)

/-- Theta coordinates are multiplied by the factor of automorphy under translation by the
lattice. -/
theorem apply_add (h : HasThetaCoordinates M s φ D θ) (l : L) (z : V) (i : ι) :
    θ (z + l) i = D.factor l z * θ z i :=
  D.apply_add_of_mem_thetaSpace (h.mem_thetaSpace i) l z

/-- For $`c \ne 0`, the multiple $`c \cdot \theta(z, i)` of the theta coordinates at {lean}`z` is
again a vector of homogeneous coordinates of the point {lean}`φ z`. -/
theorem isHomogeneousCoordinates_mul (h : HasThetaCoordinates M s φ D θ) (z : V) {c : ℂ}
    (hc : c ≠ 0) :
    (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (c * θ z i) := by
  simpa only [IsUnit.unit_spec, map_mul] using (h.isHomogeneousCoordinates z).units_mul
    ((IsUnit.mk0 c hc).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom).unit

/-- Theta coordinates for a family of sections are theta coordinates for each reindexing
$`s \circ e` of the family, in particular for each of its subfamilies. -/
theorem comp_sections (h : HasThetaCoordinates M s φ D θ) (e : ι' → ι) :
    HasThetaCoordinates M (s ∘ e) φ D fun z ↦ θ z ∘ e where
  mem_thetaSpace i := h.mem_thetaSpace (e i)
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).comp_sections e

open MonoidalCategory in
/-- *Theta coordinates of a tensor product.* If {lean}`θ` and {lean}`θ'` are systems of theta
coordinates along the same family, of types {lean}`D` and {lean}`D'`, for sections $`s(i)` of
{lean}`M` and $`t(j)` of {lean}`N`, then the products $`\theta_i \cdot \theta'_j` are theta
coordinates of type $`D + D'` for the products $`s i \otimes t j`, which are sections of
$`M \otimes N`. -/
theorem tensorObj {κ : Type*} {N : X.Modules} {t : κ → Γ(N, ⊤)} {θ' : V → κ → ℂ}
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates N t φ D' θ') :
    HasThetaCoordinates (M ⊗ N) (fun p : ι × κ ↦ Scheme.Modules.tmulRight M (t p.2) (s p.1)) φ
      (D + D') fun z p ↦ θ z p.1 * θ' z p.2 where
  mem_thetaSpace p := D.mul_mem_thetaSpace_add (h.mem_thetaSpace p.1) (h'.mem_thetaSpace p.2)
  isHomogeneousCoordinates z := by
    simpa only [map_mul] using
      (h.isHomogeneousCoordinates z).tensorObj (h'.isHomogeneousCoordinates z)

/-- *Theta coordinates of a tensor power.* If {lean}`θ` is a system of theta coordinates of type
{lean}`D` for sections $`s(i)` of {lean}`M`, then the powers $`\theta_i^n` are theta coordinates of
type $`n \cdot D` for the tensor powers $`(s i)^n`, which are sections of the tensor power
{lean}`TauCeti.tensorPow M n`. -/
theorem tensorPow (h : HasThetaCoordinates M s φ D θ) (n : ℕ) :
    HasThetaCoordinates (TauCeti.tensorPow M n) (fun i ↦ Scheme.Modules.tensorPowSection (s i) n) φ
      (n • D) fun z i ↦ θ z i ^ n where
  mem_thetaSpace i := D.pow_mem_thetaSpace_nsmul (h.mem_thetaSpace i) n
  isHomogeneousCoordinates z := by
    simpa only [map_pow] using (h.isHomogeneousCoordinates z).tensorPow n

/-- For a lift {lean}`Φ` of a morphism $`g : X' \longrightarrow X`, theta coordinates along a family
{lean}`φ'` of points of {lean}`X'` for the sections $`\Phi(s(i))` are theta coordinates along the
image family of points of {lean}`X` for the sections $`s(i)`. -/
theorem of_isSectionLift {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : V → (Spec (.of ℂ) ⟶ X')} (hΦ : g.IsSectionLift M M' Φ)
    (h : HasThetaCoordinates M' (Φ ∘ s) φ' D θ) :
    HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ where
  mem_thetaSpace := h.mem_thetaSpace
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).of_isSectionLift hΦ

/-- For a lift {lean}`Φ` of a morphism $`g : X' \longrightarrow X`, theta coordinates along the
image in {lean}`X` of a family {lean}`φ'` of points of {lean}`X'`, for the sections $`s(i)`, are
theta coordinates along {lean}`φ'` for the sections $`\Phi(s(i))`. -/
theorem comp_isSectionLift {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : V → (Spec (.of ℂ) ⟶ X')} (hΦ : g.IsSectionLift M M' Φ)
    (h : HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ) :
    HasThetaCoordinates M' (Φ ∘ s) φ' D θ where
  mem_thetaSpace := h.mem_thetaSpace
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).comp_isSectionLift hΦ

/-- *Theta coordinates and lifts of morphisms.* For a lift {lean}`Φ` of a morphism
$`g : X' \longrightarrow X` and a family {lean}`φ'` of points of {lean}`X'`, theta coordinates along
{lean}`φ'` for the sections $`\Phi(s(i))` are the same as theta coordinates along the image family
of points of {lean}`X` for the sections $`s(i)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.hasThetaCoordinates_comp_iff
    {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)} {φ' : V → (Spec (.of ℂ) ⟶ X')}
    (hΦ : g.IsSectionLift M M' Φ) :
    HasThetaCoordinates M' (Φ ∘ s) φ' D θ ↔ HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ :=
  ⟨of_isSectionLift hΦ, comp_isSectionLift hΦ⟩

/-- *Theta coordinates and isomorphisms of sheaves.* For an isomorphism $`e : M \cong N` of sheaves
of modules, a system of functions is a system of theta coordinates for the images under {lean}`e` of
sections $`s(i)` of {lean}`M` exactly when it is one for the sections $`s(i)`. -/
@[simp]
theorem _root_.CategoryTheory.Iso.hasThetaCoordinates_hom_app_iff {N : X.Modules}
    (e : M ≅ N) :
    HasThetaCoordinates N (fun i ↦ e.hom.app ⊤ (s i)) φ D θ ↔ HasThetaCoordinates M s φ D θ := by
  simp only [hasThetaCoordinates_iff, Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff]

/-- *Reparametrisation and rescaling of theta coordinates.* Let {lean}`θ` be a system of theta
coordinates along a family {lean}`φ` parametrized by {lean}`V`, let $`g : W \to V` be any map from a
second complex normed space, and let $`\theta_1 : W \to \iota \to \mathbb{C}` be theta functions of
a type {lean}`D₁`, for a subgroup of {lean}`W`, with $`\theta_1(w, i) = u(w) \cdot \theta(g(w), i)`
for a nowhere vanishing function {lean}`u`. Then {lean}`θ₁` is a system of theta coordinates of type
{lean}`D₁` along $`\varphi \circ g`, for the same sections. -/
theorem of_forall_eq_mul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Submodule ℤ W}
    {D₁ : AppellHumbertData K} {θ₁ : W → ι → ℂ} (h : HasThetaCoordinates M s φ D θ) (g : W → V)
    {u : W → ℂ} (hu0 : ∀ w, u w ≠ 0) (hθ₁ : ∀ i, (fun w ↦ θ₁ w i) ∈ D₁.thetaSpace)
    (hθ₁u : ∀ w i, θ₁ w i = u w * θ (g w) i) : HasThetaCoordinates M s (φ ∘ g) D₁ θ₁ where
  mem_thetaSpace := hθ₁
  isHomogeneousCoordinates w := by
    -- A unit multiple of the coordinates `θ (g w)` of the point `φ (g w)`.
    simpa only [hθ₁u, Function.comp_apply] using h.isHomogeneousCoordinates_mul (g w) (hu0 w)

/-- *Theta coordinates pass to pull-backs along linear maps.* Let {lean}`A : W →L[ℂ] V` be a
continuous linear map that maps a subgroup {lean}`K` of {lean}`W` into {lean}`L`. If {lean}`θ` is a
system of theta coordinates of type {lean}`D` along {lean}`φ`, then $`\theta \circ A` is a system of
theta coordinates along $`\varphi \circ A`, of the type {lean}`D.pullback A hA` for {lean}`K`, for
the same sections. -/
theorem pullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Submodule ℤ W}
    (h : HasThetaCoordinates M s φ D θ) (A : W →L[ℂ] V) (hA : Set.MapsTo A K L) :
    HasThetaCoordinates M s (φ ∘ A) (D.pullback A hA) fun w ↦ θ (A w) where
  mem_thetaSpace i := AppellHumbertData.comp_mem_thetaSpace_pullback (h.mem_thetaSpace i) A hA
  isHomogeneousCoordinates w := h.isHomogeneousCoordinates (A w)

/-- *Theta coordinates of a pulled-back linear system.* Let $`g : X' \longrightarrow X` be a
morphism with a lift {lean}`Φ` from {lean}`M` to {lean}`M'`, and let {lean}`A : W →L[ℂ] V` be a
continuous linear map that maps a subgroup {lean}`K` of {lean}`W` into {lean}`L`. Let {lean}`φ'` be
a family of points of {lean}`X'` parametrized by {lean}`W` that {lean}`g` maps to the family
$`\varphi \circ A`. If {lean}`θ` is a system of theta coordinates of type {lean}`D` along {lean}`φ`
for the sections $`s(i)`, then $`\theta \circ A` is a system of theta coordinates of type
{lean}`D.pullback A hA` along {lean}`φ'` for the sections $`\Phi(s(i))`. -/
theorem pullback_of_isSectionLift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {K : Submodule ℤ W} {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : W → (Spec (.of ℂ) ⟶ X')} (h : HasThetaCoordinates M s φ D θ)
    (hΦ : g.IsSectionLift M M' Φ) (A : W →L[ℂ] V) (hA : Set.MapsTo A K L)
    (hφ : ∀ w, φ' w ≫ g = φ (A w)) :
    HasThetaCoordinates M' (Φ ∘ s) φ' (D.pullback A hA) fun w ↦ θ (A w) := by
  have hφ' : (fun w ↦ φ' w ≫ g) = φ ∘ A := funext hφ
  exact comp_isSectionLift hΦ (by rw [hφ']; exact h.pullback A hA)

/-- *Theta coordinates times a nowhere vanishing theta function.* The product of a system of theta
coordinates of type {lean}`D` with a nowhere vanishing theta function of type {lean}`D'` is a system
of theta coordinates of type $`D' + D`. -/
theorem mul (h : HasThetaCoordinates M s φ D θ) {u : V → ℂ} (hu : u ∈ D'.thetaSpace)
    (hu0 : ∀ z, u z ≠ 0) : HasThetaCoordinates M s φ (D' + D) fun z i ↦ u z * θ z i :=
  h.of_forall_eq_mul id hu0 (fun i ↦ D'.mul_mem_thetaSpace_add hu (h.mem_thetaSpace i))
    fun _ _ ↦ rfl

/-- *Theta coordinates of a translate.* Let {lean}`θ` be a system of theta coordinates of type
{lean}`D` along {lean}`φ`, and let $`a : V`. The twisted translates
$`z \mapsto \exp(-(B(a, z) + B(a, a) / 2)) \cdot \theta(z + a, i)` of the coordinates are a system
of theta coordinates, for the same sections, along the translated family
$`z \mapsto \varphi (z + a)`. Their type is
{lean}`D + AppellHumbertData.ofAddChar (D.riemannChar a)`: the form $`B` of {lean}`D` is unchanged
and the semicharacter is multiplied by $`\exp(2\pi i E(a, \cdot))`, for the Riemann form $`E` of
{lean}`D`. -/
theorem twistedTranslate (h : HasThetaCoordinates M s φ D θ) (a : V) :
    HasThetaCoordinates M s (fun z ↦ φ (z + a))
      (D + AppellHumbertData.ofAddChar (D.riemannChar a))
      fun z i ↦ D.twistedTranslate a (fun w ↦ θ w i) z :=
  h.of_forall_eq_mul (· + a) (fun _ ↦ Complex.exp_ne_zero _)
    (fun i ↦ AppellHumbertData.twistedTranslate_mem_thetaSpace (h.mem_thetaSpace i) a)
    fun z _ ↦ D.twistedTranslate_apply a _ z

/-- *Theta coordinates are unique up to a nowhere vanishing function.* Two systems of theta
coordinates along the same family for the same sections, of any types, differ by a nowhere
vanishing function. -/
theorem exists_eq_mul (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ') :
    ∃ u : V → ℂ, (∀ z, u z ≠ 0) ∧ ∀ z i, θ' z i = u z * θ z i := by
  choose u hu using fun z ↦ (h.isHomogeneousCoordinates z).exists_units_eq_mul
    (h'.isHomogeneousCoordinates z)
  refine ⟨fun z ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (u z), fun z ↦ ?_, fun z i ↦ ?_⟩
  · exact ((u z).isUnit.map (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero
  · have := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (hu z i)
    simpa only [map_mul, Iso.inv_hom_id_apply] using this

/-- *The multiplier between two systems of theta coordinates is a theta function.* Let {lean}`θ` and
{lean}`θ'` be systems of theta coordinates of types {lean}`D` and {lean}`D'` along the same family
for the same sections, and suppose that the $`\theta_i` have no common zero. Then
$`\theta' = u \cdot \theta` for a theta function $`u` of type $`D' - D`. -/
theorem exists_mem_thetaSpace_sub_forall_eq_mul (h : HasThetaCoordinates M s φ D θ)
    (h' : HasThetaCoordinates M s φ D' θ') (hθ : ∀ z, ∃ i, θ z i ≠ 0) :
    ∃ u ∈ (D' - D).thetaSpace, ∀ z i, θ' z i = u z * θ z i := by
  obtain ⟨v, -, hv⟩ := h.exists_eq_mul h'
  obtain ⟨u, hu, huθ⟩ := AppellHumbertData.exists_mem_thetaSpace_sub_forall_eq_mul
    h.mem_thetaSpace h'.mem_thetaSpace hθ fun i j z ↦ by rw [hv z j, hv z i]; ring
  exact ⟨u, hu, fun z i ↦ congrFun (huθ i) z⟩

/-- *Theta coordinates without common zero determine the Riemann form and the semicharacter.* Let
{lean}`L` be a full lattice in a finite-dimensional space {lean}`V`, and let {lean}`θ` and
{lean}`θ'` be systems of theta coordinates of types {lean}`D` and {lean}`D'` along the same family
for the same sections, such that the $`\theta_i` have no common zero. Then {lean}`D` and {lean}`D'`
have the same Riemann form and the same semicharacter, and
$`\theta'(z, i) = c \cdot \exp\big((\operatorname{form}_{D'}(z, z) - \operatorname{form}_{D}(z, z)) / 2\big) \cdot \theta(z, i)`
for a constant $`c \ne 0`. The forms {lean}`D.form` and {lean}`D'.form` themselves may differ. -/
theorem exists_ne_zero_forall_eq_mul_exp_mul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) :
    D.riemannForm = D'.riemannForm ∧ D.semichar = D'.semichar ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ z i, θ' z i = c * Complex.exp ((D'.form z z - D.form z z) / 2) * θ z i := by
  obtain ⟨v, hv0, hv⟩ := h.exists_eq_mul h'
  obtain ⟨hE, hχ, c, hc, hcθ⟩ := AppellHumbertData.exists_ne_zero_forall_eq_mul_exp_mul
    h.mem_thetaSpace h'.mem_thetaSpace hθ
    (fun z ↦ (hθ z).imp fun i hi ↦ hv z i ▸ mul_ne_zero (hv0 z) hi)
    fun i j z ↦ by rw [hv z j, hv z i]; ring
  exact ⟨hE, hχ, c, hc, fun z i ↦ hcθ i z⟩

/-- Over a full lattice in a finite-dimensional space, two systems of theta coordinates along the
same family for the same sections, the first of them, {lean}`θ`, without common zero, have types
with the same Riemann form. -/
theorem riemannForm_eq [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) : D.riemannForm = D'.riemannForm :=
  (h.exists_ne_zero_forall_eq_mul_exp_mul h' hθ).1

/-- Over a full lattice in a finite-dimensional space, two systems of theta coordinates along the
same family for the same sections, the first of them, {lean}`θ`, without common zero, have types
with the same semicharacter. -/
theorem semichar_eq [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) : D.semichar = D'.semichar :=
  (h.exists_ne_zero_forall_eq_mul_exp_mul h' hθ).2.1

/-- *Theta coordinates that separate the points have a type with positive Riemann form.* Let
{lean}`θ` be a system of theta coordinates of type {lean}`D` along {lean}`φ`, for a full lattice
{lean}`L` in a finite-dimensional space, and let $`a : V`. Suppose that the points $`\varphi z` and
{lean}`φ a` have a common vector of homogeneous coordinates only for $`z \in a + L`. Then the
Riemann form of {lean}`D` is positive.

The hypothesis holds when two complex points of {lean}`X` with a common vector of homogeneous
coordinates are equal, as for a projective embedding, and $`\varphi z = \varphi a` only for
$`z \in a + L`, as for a homomorphism {lean}`φ` with kernel {lean}`L`. -/
theorem isPositive [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (a : V)
    (ha : ∀ z v, (φ a).IsHomogeneousCoordinates M s v → (φ z).IsHomogeneousCoordinates M s v →
      z - a ∈ L) : D.IsPositive := by
  refine AppellHumbertData.isPositive_of_forall_sub_mem h.mem_thetaSpace a fun z c hc hz ↦
    ha z _ ?_ (h.isHomogeneousCoordinates z)
  -- the coordinates `θ z` of `φ z` are a nonzero multiple of the coordinates `θ a` of `φ a`
  simpa only [hz] using h.isHomogeneousCoordinates_mul a hc

section Invertible

variable [SheafOfModules.isInvertible X M]

/-- The point {lean}`φ z` lies in the locus where the section {lean}`s i` does not vanish exactly
when the theta coordinate $`\theta_i` does not vanish at {lean}`z`. -/
theorem preimage_nonvanishingLocus_eq_top_iff (h : HasThetaCoordinates M s φ D θ) (z : V) (i : ι) :
    φ z ⁻¹ᵁ M.nonvanishingLocus (s i) = ⊤ ↔ θ z i ≠ 0 :=
  (h.isHomogeneousCoordinates z).preimage_nonvanishingLocus_eq_top_iff i

/-- *Theta coordinates of sections without common zero have no common zero.* -/
theorem exists_ne_zero (h : HasThetaCoordinates M s φ D θ)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) (z : V) : ∃ i, θ z i ≠ 0 := by
  obtain ⟨i, hi⟩ := (h.isHomogeneousCoordinates z).exists_isUnit_of_isLocalRing hs
  refine ⟨i, fun h0 ↦ ?_⟩
  rw [h0, map_zero] at hi
  exact not_isUnit_zero hi

end Invertible

end HasThetaCoordinates

end TauCeti.AlgebraicGeometry
