/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.NumberTheory.Padics.UnitsCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of $`K^x` as Galois characters

Local class field theory, normalized so that a uniformizer corresponds to a geometric Frobenius
({name}`TauCeti.ClassFieldTheory.geometricArtinMap`), lets one read a continuous character $`\delta`
of $`K^x` as a character of the Galois group: a continuous character $`\psi` of $`G_K^{\mathrm{ab}}`
_corresponds_ to $`\delta` when $`\psi(\operatorname{Art}_{\mathrm{geo}}(x)) = \delta(x)` for every
$`x \in K^x`. Since the geometric Artin map has dense image, $`\psi` is unique when it exists
({name (full := TauCeti.ClassFieldTheory.continuousMonoidHom_ext_geometricArtinMap)}`continuousMonoidHom_ext_geometricArtinMap`).

* For a nonarchimedean local field $`K`, a character $`\psi` corresponds to the unramified character
  $`\mu_a : x \mapsto a^v_K(x)` exactly when $`\psi` is trivial on inertia and sends every geometric
  Frobenius to $`a`
  ({forward (full := TauCeti.ClassFieldTheory.comp_geometricArtinMap_eq_unramifiedCharacter_iff)}`comp_geometricArtinMap_eq_unramifiedCharacter_iff`).

* Over $`\mathbb{Q}_p`, the cyclotomic character corresponds to Colmez's character $`x|x|`, the unit
  part $`\mathbb{Q}_p^x \to \mathbb{Z}_p^x`
  ({forward (full := TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic)}`abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic`):
  under the arithmetic normalization the Artin symbol of $`p^k u` has cyclotomic character
  $`u^{-1}`.

* Over $`\mathbb{Q}_p`, every continuous character $`\delta` of $`\mathbb{Q}_p^x` with values in a
  profinite commutative group $`A` has a corresponding Galois character
  {forward}`ContinuousMonoidHom.padicGaloisCharacter` δ. Writing
  $`\delta = \mu_{\delta(p)} \cdot (\delta|_{\mathbb{Z}_p^x} \circ x|x|)`, it is the product of
  $`\delta|_{\mathbb{Z}_p^x}` composed with the cyclotomic character and of the unramified character
  of $`G_K^{\mathrm{ab}}` sending a geometric Frobenius to $`\delta(p)`, which exists because
  $`n \mapsto \delta(p)^n` extends continuously to $`\hat{\mathbb{Z}}` when $`A` is profinite. This
  covers Colmez's characters with values in $`k_L^\times` or $`\mathcal{O}_L^\times`, that is
  unitary characters with values in $`L^\times`.

Composing a corresponding Galois character with the arithmetic Artin map gives $`\delta^{-1}`
({forward (full := ContinuousMonoidHom.padicGaloisCharacter_artinMap)}`padicGaloisCharacter_artinMap`).

## Main definitions

* {forward}`ContinuousMonoidHom.padicGaloisCharacter` δ: the continuous character of
  $`G_{\mathbb{Q}_p}^{\mathrm{ab}}` corresponding to a continuous character $`\delta` of
  $`\mathbb{Q}_p^x` with profinite values.
* {forward}`TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv` $`p` $`A`: the correspondence a
  multiplicative equivalence between the continuous homomorphisms from $`\mathbb{Q}_p^\times` to
  $`A` and the continuous homomorphisms from $`G_{\mathbb{Q}_p}^{\mathrm{ab}}` to $`A`, with inverse
  $`\psi \mapsto \psi \circ \operatorname{Art}_{\mathrm{geo}}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.comp_geometricArtinMap_eq_unramifiedCharacter_iff`: a character
  corresponds to $`\mu_a` exactly when it is unramified and sends geometric Frobenius to $`a`.
* {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic`:
  the cyclotomic character corresponds to $`x|x|`; its arithmetic form
  {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_padicUnitPart` is
  the {tactic}`simp` normal form.
* {forward}`ContinuousMonoidHom.padicGaloisCharacter_geometricArtinMap` and
  {forward}`ContinuousMonoidHom.eq_padicGaloisCharacter`: existence and uniqueness of the Galois
  character corresponding to $`\delta`.
* {forward}`ContinuousMonoidHom.padicGaloisCharacter_padicUnitPart`: the Galois character of $`x|x|`
  is the cyclotomic character.
* {forward}`ContinuousMonoidHom.padicGaloisCharacter_mul`,
  {forward}`ContinuousMonoidHom.padicGaloisCharacter_inv` and
  {forward}`ContinuousMonoidHom.padicGaloisCharacter_injective`: the correspondence is an injective
  homomorphism.

## References

* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), Introduction §1.
* P. Colmez, _Représentations triangulines de dimension 2_, Astérisque 319 (2008), §0.1.
* P. Colmez, G. Dospinescu, V. Paškūnas, *The p-adic local Langlands correspondence for
  $`\operatorname{GL}_2(\mathbb{Q}_p)`*, Camb. J. Math. 2 (2014), §1.1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

section Unramified

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- *Unramified characters as Galois characters.* A homomorphism $`\psi : G_K^{\mathrm{ab}} \to G`
corresponds, through the geometric local Artin map, to the unramified character
$`\mu_a : x \mapsto a^v_K(x)` exactly when {lean}`ψ` is trivial on the image of inertia and sends
every geometric Frobenius to {lean}`a`. -/
theorem comp_geometricArtinMap_eq_unramifiedCharacter_iff
    {ψ : Field.absoluteGaloisGroupAbelianization K →* G} {a : G} :
    (∀ x : Kˣ, ψ (geometricArtinMap K x) = unramifiedCharacter K a x) ↔
      (∀ σ ∈ inertiaSubgroup K, ψ σ = 1) ∧
        ∀ σ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K σ⁻¹ → ψ σ = a := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (geometricArtinMap K π)
  have hτF : IsArithFrobeniusLift K τ⁻¹ :=
    isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer K hπ τ hτ
  refine ⟨fun h ↦ ?_, fun ⟨hI, hF⟩ x ↦ ?_⟩
  · -- The image of inertia consists of the Artin symbols of the units of the valuation ring.
    have hI : ∀ σ ∈ inertiaSubgroup K, ψ σ = 1 := fun σ hσ ↦ by
      obtain ⟨u, hu, hσu⟩ : (σ : Field.absoluteGaloisGroupAbelianization K) ∈
          (unitFiltration K 0).map (artinMap K) := by
        rw [map_artinMap_unitFiltration_zero]
        exact ⟨σ, hσ, rfl⟩
      have hu' : valuation K ((u⁻¹ : Kˣ) : K) = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, (mem_unitFiltration_zero u).1 hu, inv_one]
      rw [← hσu, ← inv_inv (artinMap K u), ← map_inv, ← geometricArtinMap_apply, h,
        unramifiedCharacter_apply_of_valuation_eq_one a hu']
    refine ⟨hI, fun σ hσ ↦ ?_⟩
    -- Two geometric Frobenius lifts differ by an element of inertia.
    have hστ : σ * τ⁻¹ ∈ inertiaSubgroup K := by
      simpa only [inv_inv] using (hσ.isArithFrobeniusLift_iff_inv_mul_mem).1 hτF
    have hσ' : (σ : Field.absoluteGaloisGroupAbelianization K) =
        ((σ * τ⁻¹ : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroupAbelianization K) *
          (τ : Field.absoluteGaloisGroupAbelianization K) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_cancel_right]
    rw [hσ', map_mul, hI _ hστ, one_mul, hτ, h, unramifiedCharacter_apply_of_isUniformizer a hπ]
  · -- Both sides are trivial on units and agree at the uniformizer `π`.
    refine apply_eq_unramifiedCharacter_of_isUniformizer (δ := ψ.comp (geometricArtinMap K))
      (fun u hu ↦ ?_) hπ x |>.trans ?_
    · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (geometricArtinMap K u)
      rw [MonoidHom.comp_apply, ← hσ]
      exact hI σ (mem_inertiaSubgroup_of_mk_eq_geometricArtinMap K u hu σ hσ)
    · rw [MonoidHom.comp_apply, ← hτ, hF τ hτF]

end Unramified

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Through the arithmetic local Artin map of $`\mathbb{Q}_p`, the cyclotomic character of the Artin
symbol of $`x \in \mathbb{Q}_p^x` is the inverse of the unit part $`x|x|` of {lean}`x`. -/
@[simp]
theorem abelianizedLocalCyclotomicCharacter_artinMap_padicUnitPart (x : ℚ_[p]ˣ) :
    abelianizedLocalCyclotomicCharacter p ℚ_[p] (artinMap ℚ_[p] x) = (padicUnitPart p x)⁻¹ :=
  abelianizedLocalCyclotomicCharacter_artinMap_padic p (coe_eq_zpow_valuation_mul_padicUnitPart x)

/-- *The cyclotomic character corresponds to $`x|x|`.* Through the geometric local Artin map of
$`\mathbb{Q}_p`, the cyclotomic character of the geometric Artin symbol of $`x \in \mathbb{Q}_p^x`
is the unit part $`x|x|` of {lean}`x`. -/
theorem abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic (x : ℚ_[p]ˣ) :
    abelianizedLocalCyclotomicCharacter p ℚ_[p] (geometricArtinMap ℚ_[p] x) =
      padicUnitPart p x := by
  simp

end Padic

end TauCeti.ClassFieldTheory

namespace ContinuousMonoidHom

open TauCeti TauCeti.ClassFieldTheory

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- *The Galois character attached to a character of $`\mathbb{Q}_p^x`.* For a continuous character
{lean}`δ` of $`\mathbb{Q}_p^x` with values in a profinite commutative group {lean}`A`, the
continuous character of $`G_{\mathbb{Q}_p}^{\mathrm{ab}}` that sends the geometric Artin symbol of
$`x` to $`\delta(x)` ({forward}`ContinuousMonoidHom.padicGaloisCharacter_geometricArtinMap`). It is
the restriction $`\delta|_{\mathbb{Z}_p^x}` composed with the cyclotomic character, times the
unramified character of $`G_{\mathbb{Q}_p}^{\mathrm{ab}}` sending a geometric Frobenius to
$`\delta(p)`. -/
def padicGaloisCharacter (δ : ℚ_[p]ˣ →ₜ* A) :
    Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A :=
  (δ.comp (padicIntUnitsInclusion p)).comp (abelianizedLocalCyclotomicCharacter p ℚ_[p]) *
    (zHat.lift (δ (padicPrimeUnit p))⁻¹).comp (unramifiedCoordinate ℚ_[p])

/-- The Galois character of {lean}`δ` evaluated at {lean}`σ`: {lean}`δ` of the cyclotomic character
of {lean}`σ`, times $`\delta(p)` raised to minus the unramified coordinate of {lean}`σ`. -/
theorem padicGaloisCharacter_apply (δ : ℚ_[p]ˣ →ₜ* A)
    (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) :
    padicGaloisCharacter δ σ =
      δ (padicIntUnitsInclusion p (abelianizedLocalCyclotomicCharacter p ℚ_[p] σ)) *
        zHat.lift (δ (padicPrimeUnit p))⁻¹ (unramifiedCoordinate ℚ_[p] σ) :=
  (rfl)

/-- *The Galois character of {lean}`δ` corresponds to {lean}`δ`*: it sends the geometric Artin
symbol of {lean}`x` to $`\delta(x)`. -/
theorem padicGaloisCharacter_geometricArtinMap (δ : ℚ_[p]ˣ →ₜ* A) (x : ℚ_[p]ˣ) :
    padicGaloisCharacter δ (geometricArtinMap ℚ_[p] x) = δ x := by
  -- The cyclotomic factor gives `δ(x|x|)` and the unramified factor gives `δ(p) ^ v(x)`.
  conv_rhs => rw [DFunLike.congr_fun δ.eq_unramifiedCharacter_mul_comp_padicUnitPart x]
  simp [padicGaloisCharacter_apply, mul_comm]

/-- *Uniqueness of the corresponding Galois character.* A continuous character of
$`G_{\mathbb{Q}_p}^{\mathrm{ab}}` that sends the geometric Artin symbol of every $`x` to
$`\delta(x)` is {lean}`padicGaloisCharacter δ`. -/
theorem eq_padicGaloisCharacter {δ : ℚ_[p]ˣ →ₜ* A}
    {ψ : Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A}
    (h : ∀ x : ℚ_[p]ˣ, ψ (geometricArtinMap ℚ_[p] x) = δ x) : ψ = padicGaloisCharacter δ :=
  continuousMonoidHom_ext_geometricArtinMap fun x ↦ by
    rw [h, padicGaloisCharacter_geometricArtinMap]

/-- Through the arithmetic local Artin map, the Galois character of {lean}`δ` is $`\delta^{-1}`. -/
@[simp]
theorem padicGaloisCharacter_artinMap (δ : ℚ_[p]ˣ →ₜ* A) (x : ℚ_[p]ˣ) :
    padicGaloisCharacter δ (artinMap ℚ_[p] x) = (δ x)⁻¹ := by
  rw [← inv_inv (artinMap ℚ_[p] x), ← geometricArtinMap_apply, map_inv,
    padicGaloisCharacter_geometricArtinMap]

/-- *The correspondence is multiplicative.* -/
@[simp]
theorem padicGaloisCharacter_mul (δ δ' : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacter (δ * δ') = padicGaloisCharacter δ * padicGaloisCharacter δ' :=
  (eq_padicGaloisCharacter fun x ↦ by simp).symm

/-- The trivial character corresponds to the trivial Galois character. -/
@[simp]
theorem padicGaloisCharacter_one : padicGaloisCharacter (1 : ℚ_[p]ˣ →ₜ* A) = 1 :=
  (eq_padicGaloisCharacter fun x ↦ by simp).symm

variable (p) in
/-- *The Galois character of $`x|x|` is the cyclotomic character.* -/
@[simp]
theorem padicGaloisCharacter_padicUnitPart :
    padicGaloisCharacter (padicUnitPart p) = abelianizedLocalCyclotomicCharacter p ℚ_[p] :=
  (eq_padicGaloisCharacter (abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic p)).symm

/-- *The Galois character of an unramified character* $`\mu_a` is trivial on inertia. -/
theorem padicGaloisCharacter_unramifiedCharacter_apply_of_mem_inertiaSubgroup (a : A)
    {σ : Field.absoluteGaloisGroup ℚ_[p]} (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    padicGaloisCharacter (unramifiedCharacter ℚ_[p] a) σ = 1 :=
  (comp_geometricArtinMap_eq_unramifiedCharacter_iff
    (ψ := (unramifiedCharacter ℚ_[p] a).padicGaloisCharacter.toMonoidHom) |>.1
    (padicGaloisCharacter_geometricArtinMap _)).1 σ hσ

/-- *The Galois character of an unramified character* $`\mu_a` sends every geometric Frobenius
to {lean}`a`. -/
theorem padicGaloisCharacter_unramifiedCharacter_apply_of_isArithFrobeniusLift_inv (a : A)
    {σ : Field.absoluteGaloisGroup ℚ_[p]} (hσ : IsArithFrobeniusLift ℚ_[p] σ⁻¹) :
    padicGaloisCharacter (unramifiedCharacter ℚ_[p] a) σ = a :=
  (comp_geometricArtinMap_eq_unramifiedCharacter_iff
    (ψ := (unramifiedCharacter ℚ_[p] a).padicGaloisCharacter.toMonoidHom) |>.1
    (padicGaloisCharacter_geometricArtinMap _)).2 σ hσ

end ContinuousMonoidHom

namespace TauCeti.ClassFieldTheory

open _root_.ContinuousMonoidHom

variable (p : ℕ) [Fact p.Prime]
variable (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- *Characters of $`\mathbb{Q}_p^x` are Galois characters.* For a profinite commutative group
{lean}`A`, the correspondence {lean}`fun δ ↦ padicGaloisCharacter (p := p) (A := A) δ` between
continuous characters of $`\mathbb{Q}_p^x` and of $`G_{\mathbb{Q}_p}^{\mathrm{ab}}` is a
multiplicative bijection; its inverse composes a Galois character with the geometric local Artin
map. -/
def padicGaloisCharacterEquiv :
    (ℚ_[p]ˣ →ₜ* A) ≃* (Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A) where
  toFun := padicGaloisCharacter
  invFun ψ := ψ.comp ⟨geometricArtinMap ℚ_[p], continuous_geometricArtinMap ℚ_[p]⟩
  left_inv δ := ContinuousMonoidHom.ext (padicGaloisCharacter_geometricArtinMap δ)
  right_inv _ := (eq_padicGaloisCharacter fun _ ↦ rfl).symm
  map_mul' := padicGaloisCharacter_mul

variable {p A}

/-- {name}`TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv` sends {lean}`δ` to its Galois
character. -/
@[simp]
theorem padicGaloisCharacterEquiv_apply (δ : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacterEquiv p A δ = padicGaloisCharacter δ :=
  (rfl)

/-- The inverse of {name}`TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv` evaluates a Galois
character on geometric Artin symbols. -/
@[simp]
theorem padicGaloisCharacterEquiv_symm_apply_apply
    (ψ : Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A) (x : ℚ_[p]ˣ) :
    (padicGaloisCharacterEquiv p A).symm ψ x = ψ (geometricArtinMap ℚ_[p] x) :=
  (rfl)

end TauCeti.ClassFieldTheory

namespace ContinuousMonoidHom

open TauCeti.ClassFieldTheory

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- *The correspondence is injective*: a character of $`\mathbb{Q}_p^x` is determined by its Galois
character. -/
theorem padicGaloisCharacter_injective :
    Function.Injective (padicGaloisCharacter : (ℚ_[p]ˣ →ₜ* A) → _) :=
  (padicGaloisCharacterEquiv p A).injective

/-- *The correspondence commutes with inverses.* -/
@[simp]
theorem padicGaloisCharacter_inv (δ : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacter δ⁻¹ = (padicGaloisCharacter δ)⁻¹ :=
  map_inv (padicGaloisCharacterEquiv p A) δ

end ContinuousMonoidHom
