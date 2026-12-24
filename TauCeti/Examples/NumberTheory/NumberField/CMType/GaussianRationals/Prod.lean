/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Etale.Idempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm of a CM type on $`\mathbb{Q}(i) \times \mathbb{Q}(i)`

This file checks the reflex norm of {name}`TauCeti.CMType` on the CM algebra
$`E = \mathbb{Q}(i) \times \mathbb{Q}(i)`, which is not a field, with the CM type
$`\Psi = \operatorname{prod}(\Phi, \iota\Phi)` (see {name}`TauCeti.CMType.prod`)
({forward}`TauCeti.GaussianRationalsCMType.Square.Ψ`) made of $`\Phi = \{i \mapsto I\}` on the first
factor and $`\iota\Phi = \{i \mapsto -I\}` on the second.

The embeddings of {forward (full := TauCeti.GaussianRationalsCMType.Square.E)}`E` factor through the
projections ({name}`RingHom.exists_eq_comp_fst_or_snd`) and have nonzero kernels
({forward}`TauCeti.GaussianRationalsCMType.Square.ker_ne_bot`), so no embedding of
{forward (full := TauCeti.GaussianRationalsCMType.Square.E)}`E` has an inverse. The reflex field of
{forward (full := TauCeti.GaussianRationalsCMType.Square.Ψ)}`Ψ` is $`\mathbb{Q}(I)`
({forward (full := TauCeti.GaussianRationalsCMType.Square.reflexField_Ψ)}`reflexField_Ψ`), and the
reflex norm $`N_{\Psi} : \mathbb{Q}(I) \to E` is the pair of the reflex norms of the Gaussian field,
$`N_{\Psi}(a) = (N_{\Phi}(a), N_{\iota\Phi}(a))`
({forward (full := TauCeti.GaussianRationalsCMType.Square.reflexNorm_Ψ_eq_prod)}`reflexNorm_Ψ_eq_prod`);
for instance $`N_{\Psi}(2 + I) = (2 + i, 2 - i)`
({forward (full := TauCeti.GaussianRationalsCMType.Square.reflexNorm_Ψ_two_add_I)}`reflexNorm_Ψ_two_add_I`).
The representation of {forward (full := TauCeti.GaussianRationalsCMType.Square.E)}`E` over
$`\mathbb{Q}(I)` with the type trace is
{forward (full := TauCeti.GaussianRationalsCMType.Square.E)}`E` itself, with $`a \in \mathbb{Q}(I)`
acting by $`\sigma(a) = (\varphi^{-1}(a), (\iota\varphi)^{-1}(a))`
({forward (full := TauCeti.GaussianRationalsCMType.Square.reflexNorm_Ψ)}`reflexNorm_Ψ`): no inverse
of an embedding of {forward (full := TauCeti.GaussianRationalsCMType.Square.E)}`E` is used, only the
inverses of the isomorphisms $`\theta_1, \theta_2 : \mathbb{Q}(i) \simeq \mathbb{Q}(I)` of the
factors.
-/

public section

open NumberField IntermediateField

namespace TauCeti.GaussianRationalsCMType.Square

/-- The CM algebra $`\mathbb{Q}(i) \times \mathbb{Q}(i)`. -/
abbrev E : Type := K × K

-- A number field is étale over `ℚ`, so `ℚ(i) × ℚ(i)` is too (`TauCeti.Algebra.Etale.prod`); hence
-- it is formally unramified over `ℚ` and its reflex norms are defined.
attribute [local instance] Algebra.Etale.of_isSeparable

/-- The CM type
$`\Psi = \{\varphi \circ \operatorname{fst}, \iota\varphi \circ \operatorname{snd}\}` on
$`\mathbb{Q}(i) \times \mathbb{Q}(i)`: $`\Phi = \{i \mapsto I\}` on the first factor and
$`\iota\Phi = \{i \mapsto -I\}` on the second. -/
noncomputable def Ψ : CMType E := CMType.prod Φ (star Φ)

/-! Embeddings of $`\mathbb{Q}(i) \times \mathbb{Q}(i)` factor through the projections
({name}`RingHom.exists_eq_comp_fst_or_snd`). -/

example (ψ : E →+* ℂ) :
    (∃ ψ' : K →+* ℂ, ψ = ψ'.comp (RingHom.fst K K)) ∨
      ∃ ψ' : K →+* ℂ, ψ = ψ'.comp (RingHom.snd K K) :=
  RingHom.exists_eq_comp_fst_or_snd ψ

/-- *Embeddings of $`\mathbb{Q}(i) \times \mathbb{Q}(i)` have nonzero kernels.* -/
theorem ker_ne_bot (ψ : E →+* ℂ) : RingHom.ker ψ ≠ ⊥ := by
  intro h
  -- `(1, 0) * (0, 1) = 0`, so `ψ` kills `(1, 0)` or `(0, 1)`.
  have h1 : ψ (1, 0) * ψ (0, 1) = 0 := by simp [← map_mul, Prod.mk_zero_zero]
  rcases mul_eq_zero.1 h1 with h0 | h0 <;>
    simpa [Prod.ext_iff] using (RingHom.injective_iff_ker_eq_bot ψ).2 h (h0.trans (map_zero ψ).symm)

/-- The reflex field of {name}`Ψ` is the compositum of those of {name}`Φ` and $`\iota\Phi`, both
$`\mathbb{Q}(I)`. -/
theorem reflexField_Ψ : Ψ.reflexField = Φ.reflexField := by
  simp [Ψ, CMType.reflexField_star]

/-- {name}`φ` maps $`\mathbb{Q}(i)` onto the reflex field. -/
noncomputable def θ₁ : K ≃+* Φ.reflexField :=
  ((AlgEquiv.ofInjectiveField φ.toRatAlgHom).trans
    (IntermediateField.equivOfEq
      (CMType.reflexField_eq_fieldRange_of_coe_eq_singleton coe_Φ).symm)).toRingEquiv

@[simp]
theorem coe_θ₁ (c : K) : (θ₁ c : ℂ) = φ c := (rfl)

@[simp]
theorem φ_θ₁_symm (a : Φ.reflexField) : φ (θ₁.symm a) = a := by
  rw [← coe_θ₁, RingEquiv.apply_symm_apply]

/-- $`\iota\varphi` maps $`\mathbb{Q}(i)` onto the reflex field. -/
noncomputable def θ₂ : K ≃+* Φ.reflexField :=
  ((AlgEquiv.ofInjectiveField (star φ).toRatAlgHom).trans
    (IntermediateField.equivOfEq
      ((CMType.reflexField_eq_fieldRange_of_coe_eq_singleton coe_star_Φ).symm.trans
        (CMType.reflexField_star Φ)))).toRingEquiv

@[simp]
theorem coe_θ₂ (c : K) : (θ₂ c : ℂ) = star φ c := (rfl)

theorem star_φ_θ₂_symm (a : Φ.reflexField) : star φ (θ₂.symm a) = a := by
  rw [← coe_θ₂, RingEquiv.apply_symm_apply]

/-- The reflex field $`\mathbb{Q}(I)` acting on $`\mathbb{Q}(i) \times \mathbb{Q}(i)` through
$`(\theta_1^{-1}, \theta_2^{-1})`. -/
noncomputable def σ : Φ.reflexField →+* E := θ₁.symm.toRingHom.prod θ₂.symm.toRingHom

@[simp]
theorem σ_apply (a : Φ.reflexField) : σ a = (θ₁.symm a, θ₂.symm a) := (rfl)

/-- *The reflex norm of {name}`Ψ`:*
$`N_{\Psi}(a) = (\theta_1^{-1}(a), \theta_2^{-1}(a)) = (\varphi^{-1}(a), (\iota\varphi)^{-1}(a))`.
-/
theorem reflexNorm_Ψ (a : Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le a = σ a := by
  -- `N_Ψ(a)` is the determinant of `a` on `ℚ(i) × ℚ(i)`, free of rank one over itself, with `ℚ(I)`
  -- acting through `σ`.
  let : Module Φ.reflexField E := Module.compHom E σ
  have hsmul (a : Φ.reflexField) (v : E) : a • v = σ a * v := rfl
  have : SMulCommClass E Φ.reflexField E :=
    ⟨fun c a v ↦ by simp only [hsmul, smul_eq_mul, mul_left_comm c (σ a) v]⟩
  -- `ℚ(i) × ℚ(i) ≃ ℚ(I) × ℚ(I)` over `ℚ(I)` through `θ₁ × θ₂`.
  let e : E ≃ₗ[Φ.reflexField] Φ.reflexField × Φ.reflexField :=
    { (θ₁.prodCongr θ₂).toAddEquiv with
      map_smul' := fun a v ↦ by
        ext <;> simp [hsmul, σ] }
  have : FiniteDimensional Φ.reflexField E := Module.Finite.equiv e.symm
  have htr (c : E) : (LinearMap.trace Φ.reflexField E (DistribSMul.toLinearMap _ E c) : ℂ) =
      Ψ.typeTrace c := by
    obtain ⟨c₁, c₂⟩ := c
    rw [← LinearMap.trace_conj' _ e]
    have : e.conj (DistribSMul.toLinearMap Φ.reflexField E (c₁, c₂)) =
        (θ₁ c₁ • LinearMap.id).prodMap (θ₂ c₂ • LinearMap.id) := by
      ext <;> simp [e, LinearEquiv.conj_apply]
    rw [this, Ψ, CMType.typeTrace_prod, CMType.typeTrace_eq_of_coe_eq_singleton coe_Φ,
      CMType.typeTrace_eq_of_coe_eq_singleton coe_star_Φ]
    simp [LinearMap.trace_prodMap']
  rw [CMType.reflexNorm_eq_smulDet Ψ _ E htr,
    smulDet_eq_pow_of_smul_eq (c := σ a) fun v ↦ hsmul a v, Module.finrank_self, pow_one]

/-- *The reflex norm of {name}`Ψ` is the pair of the Gaussian reflex norms* of {name}`Φ` and
$`\iota\Phi`: $`N_{\Psi}(a) = (N_{\Phi}(a), N_{\iota\Phi}(a))`. -/
theorem reflexNorm_Ψ_eq_prod (a : Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le a =
      (Φ.reflexNorm le_rfl a,
        (star Φ).reflexNorm le_rfl ⟨a, (CMType.reflexField_star Φ).symm ▸ a.property⟩) := by
  rw [reflexNorm_Ψ, σ_apply]
  exact Prod.ext (CMType.reflexNorm_apply_of_coe_eq_singleton coe_Φ (φ_θ₁_symm a).symm).symm
    (CMType.reflexNorm_apply_of_coe_eq_singleton coe_star_Φ (star_φ_θ₂_symm a).symm).symm

/-- *The Check $`N_{\Psi}(2 + I) = (2 + i, 2 - i)`.* -/
theorem reflexNorm_Ψ_two_add_I (h : 2 + Complex.I ∈ Φ.reflexField) :
    Ψ.reflexNorm reflexField_Ψ.le ⟨2 + Complex.I, h⟩ = (2 + ζ, 2 - ζ) := by
  rw [reflexNorm_Ψ, σ_apply]
  refine Prod.ext (θ₁.symm_apply_eq.2 (Subtype.ext ?_)) (θ₂.symm_apply_eq.2 (Subtype.ext ?_))
  · rw [coe_θ₁, φ_two_add_ζ]
  · rw [coe_θ₂, star_φ_two_sub_ζ]

end TauCeti.GaussianRationalsCMType.Square
