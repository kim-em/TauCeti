/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Representation
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Twist
public import TauCeti.RepresentationTheory.FriedbergJacquet.SymmetricRepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The contraction torsor of the unitary Friedberg–Jacquet pair

Let $`(W_1, h_1)` and $`(W_2, h_2)` be finite-dimensional signed hermitian spaces of the same sign
over a field $`K` with involution, for instance hermitian spaces over a quadratic extension $`E/F`,
and let $`r_1(X) = -X X^{\tau}` be the signed contraction of $`X : W_2 \to W_1`
({name}`TauCeti.FriedbergJacquet.leftContraction`). On the invertible maps $`X : W_2 \simeq W_1`,
this file shows that $`r_1` is a torsor under the right action $`X \mapsto X u` of the unitary group
$`U(W_2)`, describes its image, and identifies the stabilizers of the symmetric representation with
centralizers in $`U(W_1)`. All statements are about points over $`K`.

* *Fibres.* $`r_1` is constant on right $`U(W_2)`-orbits, and two invertible maps $`X`, $`Y` have
  the same contraction exactly when $`X^{-1} Y` lies in $`U(W_2)`. So the orbit map $`u \mapsto X u`
  is a bijection from $`U(W_2)` onto the invertible part of the fibre of $`r_1` through $`X`
  ({forward}`TauCeti.FriedbergJacquet.leftContractionFiberEquiv`).
* *Image.* The contraction of an invertible map is invertible and self-adjoint. An invertible
  self-adjoint $`y` is the contraction of an invertible map exactly when the hermitian form
  $`-h_1(\cdot, y^{-1} \cdot)`, the twist of $`h_1` by $`-y^{-1}`, is isometric to $`h_2`
  ({forward}`TauCeti.FriedbergJacquet.exists_leftContraction_eq_neg_symm_iff_equivalent`). No
  surjectivity onto all invertible self-adjoint endomorphisms holds in general: over an unramified
  quadratic extension of local fields, with $`h_1 = h_2` the norm form $`(v, w) \mapsto \sigma(v) w`
  in rank one, $`-\pi` is not the contraction $`-N(z)` of any $`z`.
* *Stabilizers.* For invertible $`X`, the projection $`(g_1, g_2) \mapsto g_1` is an isomorphism
  from the stabilizer $`H_X` of $`X` in $`U(W_1) \times U(W_2)` onto the centralizer of $`r_1(X)` in
  $`U(W_1)`, with inverse $`t \mapsto (t, X^{-1} t X)`
  ({forward}`TauCeti.FriedbergJacquet.stabilizerEquivStabilizerLeftContraction`). The centralizer is
  the stabilizer of $`r_1(X)` for the conjugation representation of $`U(W_1)` on
  $`\operatorname{End}(W_1)` ({name}`TauCeti.SignedHermitianSpace.conjRepresentation`).

## Main definitions

* {forward}`TauCeti.FriedbergJacquet.leftContractionFiberEquiv`: the bijection $`u \mapsto X u` from
  $`U(W_2)` onto the invertible maps with the same contraction as $`X`.
* {forward}`TauCeti.FriedbergJacquet.stabilizerEquivStabilizerLeftContraction`: the isomorphism
  $`H_X \simeq T_{r_1(X)}`, $`(g_1, g_2) \mapsto g_1`.

## References

* S. Leslie, _The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods_,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1, Lemma 2.3.
* S. Leslie, _Endoscopy for unitary symmetric spaces_, arXiv:1910.09685, §3, Lemma 3.6.
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ}

variable (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)
  [FiniteDimensional K V₂]

/-! ### The fibres of the contraction -/

/-- The contraction is invariant under the right action of $`U(W_2)`: $`r_1(X u) = r_1(X)`. -/
@[simp]
theorem leftContraction_comp_isometryGroup (X : V₂ →ₗ[K] V₁) (u : H₂.form.isometryGroup) :
    leftContraction H₁ H₂ (X ∘ₗ (u : V₂ ≃ₗ[K] V₂).toLinearMap) = leftContraction H₁ H₂ X := by
  -- `X u = 1 X (u⁻¹)⁻¹` is the action of `(1, u⁻¹)`, which conjugates `r₁(X)` by `1`; the
  -- inverse in the automorphism group is `LinearEquiv.symm`, so `(u⁻¹)⁻¹ = u` holds by `rfl`.
  have hX : X ∘ₗ (u : V₂ ≃ₗ[K] V₂).toLinearMap = homRepresentation H₁ H₂ (1, u⁻¹) X := by
    rw [homRepresentation_apply]
    rfl
  rw [hX, leftContraction_homRepresentation]
  simp [LinearEquiv.one_eq_refl]

/-- Two invertible maps $`X, Y : W_2 \simeq W_1` have the same contraction exactly when $`X^{-1} Y`
lies in the unitary group $`U(W_2)`. -/
theorem leftContraction_eq_leftContraction_iff (X Y : V₂ ≃ₗ[K] V₁) :
    leftContraction H₁ H₂ X = leftContraction H₁ H₂ Y ↔
      Y.trans X.symm ∈ H₂.form.isometryGroup := by
  have := X.finiteDimensional
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · -- `X X^τ = Y Y^τ` gives `(X⁻¹ Y)^τ = Y^τ (X⁻¹)^τ = Y⁻¹ X`.
    rw [SignedHermitianSpace.mem_isometryGroup_iff_signedHermitianAdjoint_eq_symm,
      ← signedHermitianHomAdjoint_self, LinearEquiv.coe_trans,
      signedHermitianHomAdjoint_comp H₂ H₁ H₂]
    refine LinearMap.ext fun v ↦ Y.injective ?_
    have hv := LinearMap.congr_fun h (signedHermitianHomAdjoint H₁ H₂ X.symm v)
    simp only [leftContraction_apply, neg_inj,
      signedHermitianHomAdjoint_apply_signedHermitianHomAdjoint_symm_apply] at hv
    simpa using hv.symm
  · have hY : (Y : V₂ →ₗ[K] V₁) =
        (X : V₂ →ₗ[K] V₁) ∘ₗ ((⟨_, hu⟩ : H₂.form.isometryGroup) : V₂ ≃ₗ[K] V₂).toLinearMap :=
      LinearMap.ext fun v ↦ by simp
    rw [hY, leftContraction_comp_isometryGroup]

/-- *The contraction torsor.* For an invertible map $`X : W_2 \simeq W_1`, the orbit map
$`u \mapsto X u` is a bijection from the unitary group $`U(W_2)` onto the invertible maps with the
same contraction as {lean}`X`: the right action of $`U(W_2)` on each fibre of $`r_1` over the
invertible maps is free and transitive. -/
noncomputable def leftContractionFiberEquiv (X : V₂ ≃ₗ[K] V₁) :
    H₂.form.isometryGroup ≃
      {Y : V₂ ≃ₗ[K] V₁ // leftContraction H₁ H₂ Y = leftContraction H₁ H₂ X} where
  toFun u := ⟨(u : V₂ ≃ₗ[K] V₂).trans X, by
    rw [LinearEquiv.coe_trans, leftContraction_comp_isometryGroup]⟩
  invFun Y := ⟨Y.val.trans X.symm,
    (leftContraction_eq_leftContraction_iff H₁ H₂ X Y).1 Y.property.symm⟩
  left_inv u := Subtype.ext <| LinearEquiv.ext fun v ↦ by simp
  right_inv Y := Subtype.ext <| LinearEquiv.ext fun v ↦ by simp

@[simp]
theorem coe_leftContractionFiberEquiv_apply (X : V₂ ≃ₗ[K] V₁) (u : H₂.form.isometryGroup) :
    (leftContractionFiberEquiv H₁ H₂ X u : V₂ ≃ₗ[K] V₁) = (u : V₂ ≃ₗ[K] V₂).trans X :=
  (rfl)

@[simp]
theorem coe_leftContractionFiberEquiv_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (Y : {Y : V₂ ≃ₗ[K] V₁ // leftContraction H₁ H₂ Y = leftContraction H₁ H₂ X}) :
    ((leftContractionFiberEquiv H₁ H₂ X).symm Y : V₂ ≃ₗ[K] V₂) = (Y : V₂ ≃ₗ[K] V₁).trans X.symm :=
  (rfl)

/-! ### The image of the contraction -/

/-- The contraction $`r_1(X)` of an invertible map $`X : W_2 \simeq W_1` is invertible. -/
theorem bijective_leftContraction (X : V₂ ≃ₗ[K] V₁) :
    Function.Bijective (leftContraction H₁ H₂ X) := by
  have := X.finiteDimensional
  refine Function.bijective_iff_has_inverse.2
    ⟨fun v ↦ -signedHermitianHomAdjoint H₁ H₂ X.symm (X.symm v), fun v ↦ ?_, fun v ↦ ?_⟩
  · simp
  · simp

/-- *The image of the contraction.* Let {lean}`a` be a self-adjoint automorphism of $`W_1` and
$`y = -a^{-1}`. Then $`y` is the contraction $`r_1(X)` of an invertible map $`X : W_2 \simeq W_1`
exactly when $`h_2` is isometric to the twist $`h_1(\cdot, a \cdot) = -h_1(\cdot, y^{-1} \cdot)` of
$`h_1`; such an $`X` is then an isometry from $`h_2` onto that twist. Every invertible self-adjoint
$`y` is of this form, with $`a = -y^{-1}` self-adjoint since the adjoint is linear and the inverse
of a self-adjoint automorphism is self-adjoint
({name}`TauCeti.signedHermitianAdjoint_symm_of_signedHermitianAdjoint_eq`). -/
theorem exists_leftContraction_eq_neg_symm_iff_equivalent [FiniteDimensional K V₁]
    (a : V₁ ≃ₗ[K] V₁)
    (ha : signedHermitianAdjoint H₁ a = a) :
    (∃ X : V₂ ≃ₗ[K] V₁, leftContraction H₁ H₂ X = -(a.symm : Module.End K V₁)) ↔
      H₂.Equivalent (H₁.twist a ha) := by
  refine ⟨fun ⟨X, hX⟩ ↦ (⟨X, fun v w ↦ ?_⟩ : SignedHermitianSpace.IsometryEquiv _ _).equivalent,
    fun h ↦ ?_⟩
  · -- `X X^τ = a⁻¹` gives `X^τ a X = 1`.
    have hw : signedHermitianHomAdjoint H₂ H₁ X (a (X w)) = w := X.injective <| by
      simpa using LinearMap.congr_fun hX (a (X w))
    have h := signedHermitianHomAdjoint_form_right H₂ H₁ (X : V₂ →ₗ[K] V₁) v (a (X w))
    rw [hw] at h
    simpa using h.symm
  · -- An isometry `f : h₂ ≃ h₁(·, a ·)` has adjoint `f^τ = f⁻¹ a⁻¹` for `h₁`.
    obtain ⟨f⟩ := h.nonempty
    refine ⟨f.toLinearEquiv, ?_⟩
    have hadj : signedHermitianHomAdjoint H₂ H₁ f.toLinearEquiv =
        (f.toLinearEquiv.symm : V₁ →ₗ[K] V₂) ∘ₗ (a.symm : Module.End K V₁) := by
      refine signedHermitianHomAdjoint_unique H₂ H₁ fun v w ↦ ?_
      have h := f.map_app v (f.symm (a.symm w))
      simp only [SignedHermitianSpace.twist_form_apply,
        SignedHermitianSpace.IsometryEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
      simpa using h
    refine LinearMap.ext fun v ↦ ?_
    simp [leftContraction_apply, hadj]

/-! ### Stabilizers -/

/-- An element $`t \in U(W_1)` stabilizes $`r_1(X)` under conjugation exactly when
$`r_1(t X) = r_1(X)`. -/
private theorem leftContraction_trans_eq_iff (X : V₂ ≃ₗ[K] V₁) (t : H₁.form.isometryGroup) :
    leftContraction H₁ H₂ (X.trans (t : V₁ ≃ₗ[K] V₁)) = leftContraction H₁ H₂ X ↔
      t ∈ H₁.conjRepresentation.stabilizer (leftContraction H₁ H₂ X) := by
  have hX : ((X.trans (t : V₁ ≃ₗ[K] V₁) : V₂ ≃ₗ[K] V₁) : V₂ →ₗ[K] V₁) =
      homRepresentation H₁ H₂ (t, 1) X :=
    LinearMap.ext fun v ↦ by simp [homRepresentation_apply, LinearEquiv.one_eq_refl]
  rw [hX, leftContraction_homRepresentation, Representation.mem_stabilizer,
    SignedHermitianSpace.conjRepresentation_apply]

/-- *Stabilizers and centralizers.* For an invertible map $`X : W_2 \simeq W_1`, the projection
$`(g_1, g_2) \mapsto g_1` is an isomorphism from the stabilizer $`H_X` of {lean}`X` in
$`U(W_1) \times U(W_2)` onto the centralizer of $`r_1(X)` in $`U(W_1)`, the stabilizer of $`r_1(X)`
under conjugation. Its inverse is $`t \mapsto (t, X^{-1} t X)`. -/
noncomputable def stabilizerEquivStabilizerLeftContraction (X : V₂ ≃ₗ[K] V₁) :
    (homRepresentation H₁ H₂).stabilizer (X : V₂ →ₗ[K] V₁) ≃*
      H₁.conjRepresentation.stabilizer (leftContraction H₁ H₂ X) where
  toFun g := ⟨g.val.fst, by
    rw [Representation.mem_stabilizer, SignedHermitianSpace.conjRepresentation_apply,
      ← leftContraction_homRepresentation, Representation.mem_stabilizer.1 g.property]⟩
  invFun t := ⟨(t, ⟨(X.trans (t : V₁ ≃ₗ[K] V₁)).trans X.symm,
      (leftContraction_eq_leftContraction_iff H₁ H₂ X _).1
        ((leftContraction_trans_eq_iff H₁ H₂ X t).2 t.property).symm⟩),
    Representation.mem_stabilizer.2 <| LinearMap.ext fun v ↦ by simp⟩
  left_inv g := by
    obtain ⟨⟨g₁, g₂⟩, hg⟩ := g
    -- `g₁ X g₂⁻¹ = X` gives `X⁻¹ g₁ X = g₂`.
    refine Subtype.ext <| Prod.ext rfl <| Subtype.ext <| LinearEquiv.ext fun v ↦ ?_
    have h := LinearMap.congr_fun (Representation.mem_stabilizer.1 hg) ((g₂ : V₂ ≃ₗ[K] V₂) v)
    simp only [homRepresentation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h
    simp [h]
  right_inv t := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_stabilizerEquivStabilizerLeftContraction_apply (X : V₂ ≃ₗ[K] V₁)
    (g : (homRepresentation H₁ H₂).stabilizer (X : V₂ →ₗ[K] V₁)) :
    (stabilizerEquivStabilizerLeftContraction H₁ H₂ X g : H₁.form.isometryGroup) = g.val.fst :=
  (rfl)

@[simp]
theorem fst_stabilizerEquivStabilizerLeftContraction_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (t : H₁.conjRepresentation.stabilizer (leftContraction H₁ H₂ X)) :
    ((stabilizerEquivStabilizerLeftContraction H₁ H₂ X).symm t).val.fst = t :=
  (rfl)

/-- The second component of the inverse of $`H_X \simeq T_{r_1(X)}` is $`X^{-1} t X`. -/
@[simp]
theorem coe_snd_stabilizerEquivStabilizerLeftContraction_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (t : H₁.conjRepresentation.stabilizer (leftContraction H₁ H₂ X)) :
    (((stabilizerEquivStabilizerLeftContraction H₁ H₂ X).symm t).val.snd : V₂ ≃ₗ[K] V₂) =
      (X.trans ((t : H₁.form.isometryGroup) : V₁ ≃ₗ[K] V₁)).trans X.symm :=
  (rfl)

end TauCeti.FriedbergJacquet
