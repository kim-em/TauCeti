/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting symplectic forms along linear equivalences

A real-linear isomorphism $`e` from $`V` to $`W` carries a symplectic form $`\omega` on $`V` to one
on $`W` by pushing the arguments back along {name}`LinearEquiv.symm` of $`e`:
$`\operatorname{transport}(\omega, e)(v, w) = \omega(e^{-1}(v), e^{-1}(w))`. This is the symplectic
companion of {name}`TauCeti.AlmostComplexStructure.transport` (in
{module}`TauCeti.Geometry.Symplectic.Transport`): together they make $`e` simultaneously a
symplectomorphism and a complex-linear isomorphism, so every compatibility relation between
$`\omega` and an almost complex structure $`J` is preserved when both are transported along $`e`.

This is the pointwise linear algebra behind bundle-level naturality: a symplectic form on a vector
bundle is given fiberwise, and a change of trivialization acts on each fiber by exactly this
transport. The underlying form transport reuses Mathlib's {name}`LinearMap.BilinForm.congr` and
{name}`LinearMap.BilinForm.Nondegenerate.congr`.

## Main declarations

* {forward}`TauCeti.SymplecticForm.transport`: the symplectic form
  $`\operatorname{transport}(\omega, e)` on $`W` obtained by transporting $`\omega` along $`e` from
  $`V` to $`W`.
* {forward}`TauCeti.SymplecticForm.transport_refl` /
  {forward (full := TauCeti.SymplecticForm.transport_trans)}`transport_trans` /
  {forward (full := TauCeti.SymplecticForm.transport_symm_transport)}`transport_symm_transport` /
  {forward (full := TauCeti.SymplecticForm.transport_transport_symm)}`transport_transport_symm`:
  functoriality of transport in the linear equivalence.
* {forward}`TauCeti.SymplecticForm.transport_apply_apply`: $`e` is a symplectomorphism onto the
  transported form, $`\operatorname{transport}(\omega, e)(e(v), e(w)) = \omega(v, w)`.
* {forward}`TauCeti.SymplecticForm.IsSymplectomorphism`: a linear equivalence $`e` with
  $`\omega_2(e v, e w) = \omega_1(v, w)`, together with its pointwise and transport
  characterizations.
* {forward}`TauCeti.SymplecticForm.IsSymplectomorphism.exists_iff_of_forall_apply_eq`: endomorphisms
  conjugate by a symplectomorphism have Hamiltonians $`v \mapsto \omega(A v, v)` with the same
  values.
* {forward}`TauCeti.SymplecticForm.apply_apply_of_leftInverse`: in finite dimension, a left inverse
  of a linear map preserving $`\omega` preserves $`\omega`.
* {forward}`TauCeti.SymplecticForm.Invariant.transport`,
  {forward (full := TauCeti.SymplecticForm.Tames.transport)}`Tames.transport`,
  {forward (full := TauCeti.SymplecticForm.Compatible.transport)}`Compatible.transport`: invariance,
  tameness, and compatibility of a pair $`(\omega, J)` transport along $`e` to the pair
  $`(\operatorname{transport}(\omega, e), \operatorname{transport}(J, e))`.

The conventions follow McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_,
Section 2.1, where a symplectomorphism carries a compatible triple to a compatible triple.
-/

@[expose] public section

namespace TauCeti

namespace SymplecticForm

variable {V W X : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup X] [Module ℝ X]

/-- Transport a symplectic form along a real-linear equivalence {lean}`e : V ≃ₗ[ℝ] W` by pushing the
arguments back along {lean}`e.symm`.

The underlying bilinear form is {lean}`LinearMap.BilinForm.congr e` applied to {lean}`ω`,
equivalently {lean}`fun v w => ω.toBilinForm (e.symm v) (e.symm w)`; it stays alternating and
nondegenerate because {lean}`e.symm` is a linear bijection. -/
noncomputable def transport (ω : SymplecticForm V) (e : V ≃ₗ[ℝ] W) : SymplecticForm W where
  toBilinForm := LinearMap.BilinForm.congr e ω.toBilinForm
  isAlt := fun w => by
    rw [LinearMap.BilinForm.congr_apply]
    exact ω.isAlt.self_eq_zero (e.symm w)
  nondegenerate := ω.nondegenerate.congr e

@[simp]
lemma transport_toBilinForm (ω : SymplecticForm V) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e).toBilinForm = LinearMap.BilinForm.congr e ω.toBilinForm := rfl

@[simp]
lemma transport_apply (ω : SymplecticForm V) (e : V ≃ₗ[ℝ] W) (v w : W) :
    ω.transport e v w = ω (e.symm v) (e.symm w) := rfl

/-- Transporting along the identity equivalence does nothing. -/
@[simp]
lemma transport_refl (ω : SymplecticForm V) :
    ω.transport (LinearEquiv.refl ℝ V) = ω :=
  toBilinForm_injective (by simp [transport_toBilinForm])

/-- Transport is functorial: transporting along {lean}`e₁` then {lean}`e₂` is transporting along
their composite. -/
@[simp]
lemma transport_trans (ω : SymplecticForm V) (e₁ : V ≃ₗ[ℝ] W) (e₂ : W ≃ₗ[ℝ] X) :
    (ω.transport e₁).transport e₂ = ω.transport (e₁ ≪≫ₗ e₂) :=
  toBilinForm_injective <| by
    simp only [transport_toBilinForm]
    rw [LinearMap.BilinForm.congr_congr]

/-- Transporting forward along {lean}`e` and back along {lean}`e.symm` returns the original form. -/
lemma transport_symm_transport (ω : SymplecticForm V) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e).transport e.symm = ω :=
  toBilinForm_injective <| by
    rw [transport_toBilinForm, transport_toBilinForm, ← LinearMap.BilinForm.congr_symm,
      LinearEquiv.symm_apply_apply]

/-- Transporting back along {lean}`e.symm` and forward along {lean}`e` returns the original form. -/
lemma transport_transport_symm (ω : SymplecticForm W) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e.symm).transport e = ω :=
  toBilinForm_injective <| by
    rw [transport_toBilinForm, transport_toBilinForm, ← LinearMap.BilinForm.congr_symm,
      LinearEquiv.apply_symm_apply]

/-- {lean}`e` is a symplectomorphism onto the transported form: evaluating {lean}`ω.transport e` on
images under {lean}`e` recovers {lean}`ω`. -/
lemma transport_apply_apply (ω : SymplecticForm V) (e : V ≃ₗ[ℝ] W) (v w : V) :
    ω.transport e (e v) (e w) = ω v w := by
  rw [transport_apply, e.symm_apply_apply, e.symm_apply_apply]

variable {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W} {ω₃ : SymplecticForm X}

/-- A real-linear equivalence {lean}`e : V ≃ₗ[ℝ] W` is a symplectomorphism from $`(V, \omega_1)` to
$`(W, \omega_2)` when it intertwines the two symplectic forms,
$`\omega_2(e v, e w) = \omega_1(v, w)`.

The body is {attr}`@[no_expose]`: downstream code uses this predicate through
{forward}`isSymplectomorphism_iff`, {forward}`IsSymplectomorphism.apply`, and
{forward}`isSymplectomorphism_iff_transport_eq` rather than by unfolding. -/
@[no_expose]
def IsSymplectomorphism (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W) (e : V ≃ₗ[ℝ] W) :
    Prop :=
  ∀ v w, ω₂ (e v) (e w) = ω₁ v w

/-- A linear equivalence is a symplectomorphism exactly when it preserves the symplectic forms
pointwise. -/
lemma isSymplectomorphism_iff {e : V ≃ₗ[ℝ] W} :
    IsSymplectomorphism ω₁ ω₂ e ↔ ∀ v w, ω₂ (e v) (e w) = ω₁ v w :=
  Iff.rfl

/-- Apply a symplectomorphism hypothesis to two vectors. -/
lemma IsSymplectomorphism.apply {e : V ≃ₗ[ℝ] W} (h : IsSymplectomorphism ω₁ ω₂ e) (v w : V) :
    ω₂ (e v) (e w) = ω₁ v w :=
  h v w

/-- A linear equivalence is a symplectomorphism exactly when {lean}`ω₂` is the transport of
{lean}`ω₁` along that equivalence. -/
lemma isSymplectomorphism_iff_transport_eq {e : V ≃ₗ[ℝ] W} :
    IsSymplectomorphism ω₁ ω₂ e ↔ ω₁.transport e = ω₂ := by
  constructor
  · intro h
    apply toBilinForm_injective
    ext v w
    rw [transport_toBilinForm, LinearMap.BilinForm.congr_apply]
    simpa using (h (e.symm v) (e.symm w)).symm
  · intro h v w
    rw [← h, transport_apply_apply]

/-- The identity equivalence is a symplectomorphism. -/
@[simp]
lemma IsSymplectomorphism.refl (ω : SymplecticForm V) :
    IsSymplectomorphism ω ω (LinearEquiv.refl ℝ V) := by
  intro v w
  simp

/-- The inverse of a symplectomorphism is a symplectomorphism. -/
lemma IsSymplectomorphism.symm {e : V ≃ₗ[ℝ] W} (h : IsSymplectomorphism ω₁ ω₂ e) :
    IsSymplectomorphism ω₂ ω₁ e.symm := by
  intro v w
  have h2 := h (e.symm v) (e.symm w)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h2
  exact h2.symm

/-- Symplectomorphisms compose. -/
lemma IsSymplectomorphism.trans {e : V ≃ₗ[ℝ] W} {f : W ≃ₗ[ℝ] X}
    (h₁ : IsSymplectomorphism ω₁ ω₂ e) (h₂ : IsSymplectomorphism ω₂ ω₃ f) :
    IsSymplectomorphism ω₁ ω₃ (e.trans f) := by
  intro v w
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₂ (e v) (e w), h₁ v w]

/-- Endomorphisms conjugate by a linear symplectomorphism have Hamiltonians
$`v \mapsto \omega_1(A v, v)` and $`w \mapsto \omega_2(B w, w)` with the same values. -/
theorem IsSymplectomorphism.exists_iff_of_forall_apply_eq {A : Module.End ℝ V}
    {B : Module.End ℝ W} {e : V ≃ₗ[ℝ] W} (he : IsSymplectomorphism ω₁ ω₂ e)
    (hAB : ∀ v, e (A v) = B (e v)) (P : ℝ → Prop) : (∃ v, P (ω₁ (A v) v)) ↔ ∃ w, P (ω₂ (B w) w) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨e v, by rwa [← hAB, he.apply]⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rwa [← he.apply, hAB, e.apply_symm_apply]⟩⟩

/-- A left inverse {lean}`f'` of a linear map {lean}`f` preserving {lean}`ω` preserves {lean}`ω`,
since in finite dimension it is also a right inverse. -/
theorem apply_apply_of_leftInverse [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {f f' : V →ₗ[ℝ] V} (hf : ∀ u v, ω (f u) (f v) = ω u v) (hf' : ∀ u, f' (f u) = u)
    (u v : V) : ω (f' u) (f' v) = ω u v := by
  have hff' (w : V) : f (f' w) = w :=
    LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℝ V).1 (LinearMap.ext hf')) w
  rw [← hf, hff', hff']

section Compatible

variable {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- Transport by a linear equivalence preserves and reflects {lean}`J`-invariance. -/
@[simp]
lemma invariant_transport_iff (ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (e : V ≃ₗ[ℝ] W) : (ω.transport e).Invariant (J.transport e) ↔ ω.Invariant J := by
  constructor
  · rw [invariant_iff, invariant_iff]
    intro hinv v w
    have h := hinv (e v) (e w)
    simpa [transport_apply, AlmostComplexStructure.transport_apply] using h
  · rw [invariant_iff, invariant_iff]
    intro hinv v w
    simp only [transport_apply, AlmostComplexStructure.transport_apply,
      LinearEquiv.symm_apply_apply]
    exact hinv (e.symm v) (e.symm w)

/-- {lean}`J`-invariance transports along a linear equivalence: if {lean}`ω` is {lean}`J`-invariant,
then {lean}`ω.transport e` is invariant under the transported almost complex structure
{lean}`J.transport e`. -/
lemma Invariant.transport (hinv : ω.Invariant J) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e).Invariant (J.transport e) :=
  (invariant_transport_iff ω J e).mpr hinv

/-- Transport by a linear equivalence preserves and reflects tameness. -/
@[simp]
lemma tames_transport_iff (ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (e : V ≃ₗ[ℝ] W) : (ω.transport e).Tames (J.transport e) ↔ ω.Tames J := by
  constructor
  · intro htames v hv
    have h := htames (e v) (mt e.map_eq_zero_iff.mp hv)
    simpa [transport_apply, AlmostComplexStructure.transport_apply] using h
  · intro htames w hw
    rw [transport_apply]
    simp only [AlmostComplexStructure.transport_apply, LinearEquiv.symm_apply_apply]
    exact htames (e.symm w) (mt e.symm.map_eq_zero_iff.mp hw)

/-- Taming transports along a linear equivalence: if {lean}`ω` tames {lean}`J`, then
{lean}`ω.transport e` tames the transported almost complex structure {lean}`J.transport e`. -/
lemma Tames.transport (htames : ω.Tames J) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e).Tames (J.transport e) :=
  (tames_transport_iff ω J e).mpr htames

/-- Transport by a linear equivalence preserves and reflects compatibility. -/
@[simp]
lemma compatible_transport_iff (ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (e : V ≃ₗ[ℝ] W) : (ω.transport e).Compatible (J.transport e) ↔ ω.Compatible J := by
  rw [(ω.transport e).compatible_iff (J.transport e), ω.compatible_iff J,
    invariant_transport_iff, tames_transport_iff]

/-- Compatibility transports along a linear equivalence: if {lean}`ω` is compatible with {lean}`J`,
then {lean}`ω.transport e` is compatible with the transported almost complex structure
{lean}`J.transport e`. This expresses that {lean}`e` carries the compatible pair $`(\omega, J)` to
the compatible pair {lean}`(ω.transport e, J.transport e)`. -/
lemma Compatible.transport (h : ω.Compatible J) (e : V ≃ₗ[ℝ] W) :
    (ω.transport e).Compatible (J.transport e) :=
  (compatible_transport_iff ω J e).mpr h

end Compatible

end SymplecticForm

end TauCeti
