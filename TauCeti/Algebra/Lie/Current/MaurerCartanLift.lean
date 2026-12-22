/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Derivation
public import TauCeti.Algebra.Lie.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting loop automorphisms to the residue central extension

Let $`\Phi` be an invariant symmetric bilinear form on a Lie algebra $`L` over a commutative ring
$`R`, and let $`\hat{g} = L((t)) \oplus R K` be the residue central extension of the formal currents
$`L((t)) = R((X)) \otimes_R L`, sheared by the cocycle
$`c(u, v) = \operatorname{Res}(f dg) \Phi(x, y)` on $`u = f \otimes x`, $`v = g \otimes y`. A loop
$`g \in G(R((t)))` acts on currents by the adjoint action $`\operatorname{Ad}(g)`, which does not
preserve $`c`, because it does not commute with $`d/dt`:

$`d/dt(\operatorname{Ad}(g)(u)) = \operatorname{Ad}(g)(d/dt(u)) + [\operatorname{dlog}(g), \operatorname{Ad}(g)(u)]`,
where $`\operatorname{dlog}(g) = (dg)(g^{-1})`.

This file isolates the two properties of the pair $`(\operatorname{Ad}(g), \operatorname{dlog}(g))`
that the lift of $`\operatorname{Ad}(g)` to {forward_lean}`ĝ` needs, and constructs the lift from
them. Let $`B(f \otimes x, g \otimes y) = \operatorname{Res}(f g dt) \Phi(x, y)` be the *residue
product pairing* ({name}`TauCeti.CurrentAlgebra.residueProductPairing`), so that
$`c(u, v) = B(u, d/\operatorname{dt}(v))`
({name}`TauCeti.CurrentAlgebra.residuePairing_eq_residueProductPairing`); it is invariant when
$`\Phi` is ({name}`TauCeti.CurrentAlgebra.lieInvariant_residueProductPairing`). A Lie automorphism
$`\varphi` of the currents and a current $`\theta` form a *Maurer–Cartan pair*
({forward}`TauCeti.CurrentAlgebra.IsMaurerCartanPair`) if $`\varphi` preserves $`B` and
$`d/dt \circ \varphi = \varphi \circ d/dt + ad \theta \circ \varphi`. Then

$`c(\varphi(u), \varphi(v)) = c(u, v) - B(\theta, \varphi([u, v]))`

({forward}`TauCeti.CurrentAlgebra.residuePairing_map_map`), so $`\varphi` lifts to the Lie
automorphism

$`u + a K \mapsto \varphi u + (a - B(\theta, \varphi u)) K`

of {forward_lean}`ĝ` ({forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv`). For the level
$`\kappa = -\Phi` this is the affine lift
$`g \cdot (u + a K) = \operatorname{Ad}(g)(u) + (a + \operatorname{Res} \kappa(\operatorname{dlog}(g), \operatorname{Ad}(g)(u))) K`
of a loop, with
$`\operatorname{Res} \kappa(\operatorname{dlog}(g), \operatorname{Ad}(g)(u)) = \operatorname{Res} \kappa(g^{-1} dg, u)`.
It fixes $`K` and lies over $`\varphi`.

Maurer–Cartan pairs form a group under
$`(\varphi_1, \theta_1) (\varphi_2, \theta_2) = (\varphi_1 \varphi_2, \theta_1 + \varphi_1 \theta_2)`,
which is the crossed-homomorphism law
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g)(\operatorname{dlog}(h))`,
with unit $`(1, 0)` and inverse $`(\varphi^{-1}, -\varphi^{-1} \theta)`, and the lift is compatible
with this group law ({forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_mul`,
{forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_one`,
{forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_inv`). With $`\theta = 0`, for automorphisms
commuting with $`d/dt`, such as constant loops, the lift has no central correction. At the other
extreme, the identity and $`\theta` form a Maurer–Cartan pair exactly when $`\theta` is central
({forward}`TauCeti.CurrentAlgebra.isMaurerCartanPair_one_iff`). This is the case of the loop $`t^z`
of a central element $`z`, for instance a cocharacter of a torus acting on its Cartan subalgebra,
with $`\operatorname{dlog}(t)^z = z(t^{-1})`: its lift fixes the currents up to the central shift
$`1 \otimes y \mapsto 1 \otimes y - \Phi(z, y) K`
({forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_ofProd_one_tmul_of_mem_center`).

Nothing here needs $`R` to be a field, $`L` to be finite-dimensional or $`\Phi` to be nondegenerate.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.IsMaurerCartanPair`: $`\varphi` preserves the residue product
  pairing and $`\theta` measures its failure to commute with $`d/dt`.
* {forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv`: the lift of a Maurer–Cartan pair to the
  residue central extension.

## Main results

* {forward}`TauCeti.CurrentAlgebra.residuePairing_map_map`: the change of the residue cocycle under
  the automorphism of a Maurer–Cartan pair.
* {forward}`TauCeti.CurrentAlgebra.IsMaurerCartanPair.mul`,
  {forward}`TauCeti.CurrentAlgebra.IsMaurerCartanPair.inv`: Maurer–Cartan pairs are closed under the
  crossed-homomorphism product and inverse.
* {forward}`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_mul`: the lift of a product is the product
  of the lifts.
* {forward}`TauCeti.CurrentAlgebra.isMaurerCartanPair_one_iff`: $`(1, \theta)` is a Maurer–Cartan
  pair exactly when $`\theta` is central.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3, for the affine Kac–Moody algebra and the action of the loop group on it.
* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., Chapter 7, for the residue cocycle of
  the affine central extension.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R]

local notation "C" => currentAlgebra R L
local notation "Z" => TrivialLieModule R C R

variable [LieRing L] [LieAlgebra R L]

/-! ### Maurer–Cartan pairs -/

section MaurerCartan

variable (Φ : LinearMap.BilinForm R L)

/-- A Lie automorphism {lean}`φ` of the formal currents and a current {lean}`θ` form a
*Maurer–Cartan pair* for {lean}`Φ` if {lean}`φ` preserves the residue product pairing
$`\operatorname{Res}(f g dt) \Phi(x, y)` and {lean}`θ` measures the failure of {lean}`φ` to commute
with $`d/dt`: $`d/dt(\varphi(v)) = \varphi(d/dt(v)) + [\theta, \varphi(v)]`.

The adjoint action $`\operatorname{Ad}(g)` of a loop $`g`, with the right logarithmic derivative
$`\theta = (dg) g^{-1}`, is the motivating example: these are the properties of
$`(\operatorname{Ad}(g), \operatorname{dlog}(g))` from which the action of $`g` on the residue
central extension is built. -/
structure IsMaurerCartanPair (φ : C ≃ₗ⁅R⁆ C) (θ : C) : Prop where
  /-- {lean}`φ` preserves the residue product pairing. -/
  residueProductPairing_map_map : ∀ u v,
    residueProductPairing R L Φ (φ u) (φ v) = residueProductPairing R L Φ u v
  /-- The derivative of {lean}`φ v` is $`\varphi(d/dt(v)) + [\theta, \varphi(v)]`. -/
  vectorFieldDerivation_one_apply : ∀ v,
    vectorFieldDerivation R L 1 (φ v) = φ (vectorFieldDerivation R L 1 v) + ⁅θ, φ v⁆

namespace IsMaurerCartanPair

variable {Φ}

/-- The identity with the zero current is a Maurer–Cartan pair. -/
theorem one : IsMaurerCartanPair Φ 1 (0 : C) where
  residueProductPairing_map_map _ _ := by simp only [one_apply_eq_self]
  vectorFieldDerivation_one_apply _ := by simp [LieEquiv.one_eq_refl]

/-- Maurer–Cartan pairs are closed under the crossed-homomorphism product
$`(\varphi_1, \theta_1) (\varphi_2, \theta_2) = (\varphi_1 \varphi_2, \theta_1 + \varphi_1 \theta_2)`,
the law
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g)(\operatorname{dlog}(h))`.
-/
theorem mul {φ₁ φ₂ : C ≃ₗ⁅R⁆ C} {θ₁ θ₂ : C} (h₁ : IsMaurerCartanPair Φ φ₁ θ₁)
    (h₂ : IsMaurerCartanPair Φ φ₂ θ₂) : IsMaurerCartanPair Φ (φ₁ * φ₂) (θ₁ + φ₁ θ₂) where
  residueProductPairing_map_map u v := by
    simp only [mul_apply_eq_comp, h₁.residueProductPairing_map_map,
      h₂.residueProductPairing_map_map]
  vectorFieldDerivation_one_apply v := by
    simp only [mul_apply_eq_comp, h₁.vectorFieldDerivation_one_apply,
      h₂.vectorFieldDerivation_one_apply, map_add, LieEquiv.map_lie, add_lie]
    abel

/-- The inverse of a Maurer–Cartan pair $`(\varphi, \theta)` is
$`(\varphi^{-1}, -\varphi^{-1} \theta)`. -/
theorem inv {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) :
    IsMaurerCartanPair Φ φ⁻¹ (-φ⁻¹ θ) where
  residueProductPairing_map_map u v := by
    rw [← h.residueProductPairing_map_map]
    simp
  vectorFieldDerivation_one_apply v := by
    have hv := congrArg φ.symm (h.vectorFieldDerivation_one_apply (φ.symm v))
    rw [map_add, LieEquiv.symm_apply_apply, LieEquiv.map_lie, LieEquiv.symm_apply_apply,
      LieEquiv.apply_symm_apply] at hv
    rw [LieEquiv.coe_inv, hv, neg_lie]
    abel

end IsMaurerCartanPair

/-- The identity and a current {lean}`θ` form a Maurer–Cartan pair exactly when {lean}`θ` is
central. For an abelian Lie algebra, such as the Cartan subalgebra of a torus, every current is
central: the loop $`t^\lambda` of a cocharacter $`\lambda` acts trivially on the currents, with
$`\operatorname{dlog}(t^\lambda) = \lambda t^{-1}`. -/
theorem isMaurerCartanPair_one_iff {θ : C} :
    IsMaurerCartanPair Φ 1 θ ↔ θ ∈ LieAlgebra.center R C := by
  rw [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨fun _ _ ↦ by simp only [one_apply_eq_self], fun v ↦ ?_⟩⟩
  · have hv := h.vectorFieldDerivation_one_apply v
    simp only [one_apply_eq_self, left_eq_add] at hv
    rw [← lie_skew, hv, neg_zero]
  · simp only [one_apply_eq_self]
    rw [← lie_skew, h, neg_zero, add_zero]

variable {Φ} (hΦ : Φ.lieInvariant L)

include hΦ in
/-- *The residue cocycle under a Maurer–Cartan pair.* If $`(\varphi, \theta)` is a Maurer–Cartan
pair for an invariant form {lean}`Φ`, then the residue pairing
$`c(u, v) = \operatorname{Res}(f dg) \Phi(x, y)` satisfies
$`c(\varphi(u), \varphi(v)) = c(u, v) - B(\theta, \varphi([u, v]))`, where $`B` is the residue
product pairing. -/
theorem residuePairing_map_map {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) (u v : C) :
    residuePairing R L Φ (φ u) (φ v) =
      residuePairing R L Φ u v - residueProductPairing R L Φ θ (φ ⁅u, v⁆) := by
  have hB := lieInvariant_residueProductPairing _ _ hΦ
  -- Invariance moves `θ` out: `B(φ u, ⁅θ, φ v⁆) = -B(⁅θ, φ u⁆, φ v) = -B(θ, ⁅φ u, φ v⁆)`.
  have hθ : residueProductPairing R L Φ (φ u) ⁅θ, φ v⁆ =
      -residueProductPairing R L Φ θ ⁅φ u, φ v⁆ := by
    have h₁ := hB θ (φ u) (φ v)
    rw [← lie_skew, map_neg, LinearMap.neg_apply] at h₁
    linear_combination h₁ + hB (φ u) θ (φ v)
  rw [residuePairing_eq_residueProductPairing, residuePairing_eq_residueProductPairing,
    h.vectorFieldDerivation_one_apply, map_add, h.residueProductPairing_map_map, hθ,
    LieEquiv.map_lie, sub_eq_add_neg]

variable (hΦs : Φ.IsSymm)

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "EΦ" => LieAlgebra.ofTwoCocycle cΦ

variable (Φ) in
/-- The central correction $`u \mapsto -B(\theta, \varphi u)` of the lift of a Maurer–Cartan pair
$`(\varphi, \theta)`, as a cochain with values in the trivial module {lean}`R`. -/
private def maurerCartanCorrection (φ : C ≃ₗ⁅R⁆ C) (θ : C) : C →ₗ[R] Z :=
  (TrivialLieModule.equiv R C R).symm.toLinearMap ∘ₗ
    (-(residueProductPairing R L Φ θ ∘ₗ φ.toLinearEquiv.toLinearMap))

omit hΦ in
@[simp]
private theorem maurerCartanCorrection_apply (φ : C ≃ₗ⁅R⁆ C) (θ u : C) :
    maurerCartanCorrection Φ φ θ u =
      (TrivialLieModule.equiv R C R).symm (-residueProductPairing R L Φ θ (φ u)) :=
  (rfl)

/-- *The lift of a Maurer–Cartan pair to the residue central extension*: the Lie automorphism
$`u + a K \mapsto \varphi u + (a - B(\theta, \varphi u)) K`, where $`B` is the residue product
pairing. For a loop $`g` and the level $`\kappa = -\Phi` this is the affine action
$`\operatorname{Ad}(g)(u) + (a + \operatorname{Res} \kappa(\operatorname{dlog}(g), \operatorname{Ad}(g)(u))) K`.
-/
def maurerCartanLiftEquiv {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) : EΦ ≃ₗ⁅R⁆ EΦ :=
  ofTwoCocycle.mapEquivAdd cΦ φ (LinearEquiv.refl R Z) cΦ (maurerCartanCorrection Φ φ θ)
    fun u v ↦ by
      apply (TrivialLieModule.equiv R C R).injective
      simp [residuePairing_map_map hΦ h, sub_eq_add_neg]

variable {φ : currentAlgebra R L ≃ₗ⁅R⁆ currentAlgebra R L} {θ : currentAlgebra R L}
  (h : IsMaurerCartanPair Φ φ θ)

/-- In product coordinates the lift applies {lean}`φ` to the current and corrects the central
coordinate by $`-B(\theta, \varphi u)`. -/
@[simp]
theorem maurerCartanLiftEquiv_ofProd (u : C) (a : Z) :
    maurerCartanLiftEquiv hΦ hΦs h (ofProd cΦ (u, a)) =
      ofProd cΦ (φ u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R L Φ θ (φ u))) := by
  simp [maurerCartanLiftEquiv]

/-- Product coordinates of a transformed element of the extension. -/
@[simp]
theorem ofProd_symm_maurerCartanLiftEquiv (v : EΦ) :
    (ofProd cΦ).symm (maurerCartanLiftEquiv hΦ hΦs h v) =
      (φ ((ofProd cΦ).symm v).1, ((ofProd cΦ).symm v).2 + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R L Φ θ (φ ((ofProd cΦ).symm v).1))) := by
  simp [maurerCartanLiftEquiv]

/-- The lift lies over {lean}`φ`. -/
theorem proj_maurerCartanLiftEquiv (v : EΦ) :
    ofTwoCocycle.proj cΦ (maurerCartanLiftEquiv hΦ hΦs h v) = φ (ofTwoCocycle.proj cΦ v) :=
  ofTwoCocycle.proj_mapEquivAdd ..

/-- The lift sends a current {lean}`u` to $`\varphi u - B(\theta, \varphi u) K`. -/
theorem maurerCartanLiftEquiv_ofProd_zero (u : C) :
    maurerCartanLiftEquiv hΦ hΦs h (ofProd cΦ (u, 0)) =
      ofProd cΦ (φ u, 0) - residueProductPairing R L Φ θ (φ u) • centralElement cΦ := by
  rw [maurerCartanLiftEquiv_ofProd, ofTwoCocycle.ofProd_eq_add_smul_centralElement]
  simp [neg_smul, sub_eq_add_neg]

/-- The lift fixes the central element $`K`. -/
@[simp]
theorem maurerCartanLiftEquiv_centralElement :
    maurerCartanLiftEquiv hΦ hΦs h (centralElement cΦ) = centralElement cΦ :=
  (ofProd cΦ).symm.injective (by simp)

/-- The lift of the unit pair $`(1, 0)` is the identity. -/
@[simp]
theorem maurerCartanLiftEquiv_one :
    maurerCartanLiftEquiv hΦ hΦs (IsMaurerCartanPair.one (Φ := Φ)) = 1 :=
  LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective (by simp [LieEquiv.one_eq_refl])

/-- *The lift is multiplicative*: the lift of the product
$`(\varphi_1 \varphi_2, \theta_1 + \varphi_1 \theta_2)` of two Maurer–Cartan pairs is the product of
their lifts. -/
theorem maurerCartanLiftEquiv_mul {φ₁ φ₂ : C ≃ₗ⁅R⁆ C} {θ₁ θ₂ : C}
    (h₁ : IsMaurerCartanPair Φ φ₁ θ₁) (h₂ : IsMaurerCartanPair Φ φ₂ θ₂) :
    maurerCartanLiftEquiv hΦ hΦs (h₁.mul h₂) =
      maurerCartanLiftEquiv hΦ hΦs h₁ * maurerCartanLiftEquiv hΦ hΦs h₂ := by
  refine LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective ?_
  -- The central corrections add up because `φ₁` preserves the residue product pairing.
  have hB := h₁.residueProductPairing_map_map θ₂ (φ₂ ((ofProd cΦ).symm v).1)
  simp only [ofProd_symm_maurerCartanLiftEquiv, mul_apply_eq_comp, map_add,
    LinearMap.add_apply, hB, neg_add, Prod.mk.injEq, true_and]
  abel

/-- The lift of the inverse pair $`(\varphi^{-1}, -\varphi^{-1} \theta)` is the inverse of the lift.
-/
theorem maurerCartanLiftEquiv_inv :
    maurerCartanLiftEquiv hΦ hΦs h.inv = (maurerCartanLiftEquiv hΦ hΦs h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← maurerCartanLiftEquiv_mul]
  refine LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective ?_
  simp [LieEquiv.one_eq_refl]

/-- The lift of a Maurer–Cartan pair depends only on the pair: equal pairs have equal lifts. -/
theorem maurerCartanLiftEquiv_congr {φ' : C ≃ₗ⁅R⁆ C} {θ' : C} (h' : IsMaurerCartanPair Φ φ' θ')
    (hφ : φ = φ') (hθ : θ = θ') :
    maurerCartanLiftEquiv hΦ hΦs h = maurerCartanLiftEquiv hΦ hΦs h' := by
  subst hφ hθ
  rfl

/-- *Spectral flow.* For a central element {lean}`z` of {lean}`L`, such as a cocharacter of a torus
acting on its Cartan subalgebra, the current $`z t^{-1}` is central, and the lift of the pair
$`(1, z t^{-1})` shifts the constant current $`1 \otimes y` by $`-\Phi(z, y) K`. For the level
$`\kappa = -\Phi` this is the action $`y \mapsto y + \kappa(z, y) K` of the loop $`t^z`, whose
logarithmic derivative is $`z t^{-1}`. -/
theorem maurerCartanLiftEquiv_ofProd_one_tmul_of_mem_center {z : L}
    (hz : z ∈ LieAlgebra.center R L) (y : L) :
    maurerCartanLiftEquiv hΦ hΦs
        ((isMaurerCartanPair_one_iff Φ).2 (tmul_mem_center (HahnSeries.single (-1) 1) hz))
        (ofProd cΦ (1 ⊗ₜ y, 0)) =
      ofProd cΦ (1 ⊗ₜ y, 0) - Φ z y • centralElement cΦ := by
  rw [maurerCartanLiftEquiv_ofProd_zero]
  simp [LaurentSeries.residueProductPairing_apply]

end MaurerCartan

end TauCeti.CurrentAlgebra
