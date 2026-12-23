/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
-- Proof-only: the source of an isogeny to an elliptic curve is elliptic.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
-- Proof-only: a separable isogeny has trivial different.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
-- Proof-only: the Kähler pullback is the cotrace of Weil differentials.
import TauCeti.FieldTheory.FunctionField.Differential.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# An isogeny pulls the invariant differential back to a constant multiple

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`F`, with invariant
differentials $`\omega_1` and $`\omega_2`. The differentials of $`F(W_1)` form a one-dimensional
$`F(W_1)`-vector space spanned by $`\omega_1`, so $`\varphi^*\omega_2 = a \omega_1` for a unique
function $`a \in F(W_1)`. This file proves that $`a` is a *constant*:
$`\varphi^*\omega_2 = c \omega_1` with a unique $`c \in F` (Silverman, III.5). The same holds for
every morphism $`W_1 \to W_2`, the zero morphism pulling $`\omega_2` back to $`0`.

This constant compares the invariant differentials of isogenous curves; it is the input for
comparing their real periods.

If $`\varphi` is inseparable then $`\varphi^*\omega_2 = 0`
({name}`TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero`), so $`c = 0`. If $`\varphi`
is separable, compare divisors through the Kähler–Weil comparison, which carries the pullback
$`\varphi^*` to the cotrace of Weil differentials
({name}`TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating_map`). The divisor of the
cotrace of $`\omega_2` is $`\operatorname{Con}(\omega_2) + \operatorname{Diff}(F(W_1)/F(W_2))`. Here
$`(\omega_2) = 0` (Silverman, Proposition III.1.5) and the different of a separable isogeny vanishes
({name}`TauCeti.Isogeny.different_eq_zero`), so $`\varphi^*\omega_2` has divisor zero, like
$`\omega_1`. Hence $`a` has no zeros or poles, and since $`F` is the exact constant field of
$`F(W_1)`, $`a` is a constant.

## Main results

* {forward}`TauCeti.Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`:
  $`\varphi^*\omega_2 = c \omega_1` for a unique $`c \in F`.
* {forward}`TauCeti.Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul`: this constant
  is nonzero exactly when $`\varphi` is separable, and
  {forward (full := TauCeti.Isogeny.ne_zero_of_pullbackDifferential_eq_smul)}`ne_zero_of_pullbackDifferential_eq_smul`:
  in characteristic zero it is always nonzero.
* {forward}`TauCeti.Isogeny.Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`:
  the same for every morphism $`W_1 \to W_2`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1.5 and III.5.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.4.6 and Theorem 4.3.2.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₂.IsElliptic]

section Separable

variable [W₁.IsElliptic] (φ : Isogeny W₁ W₂)
  [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]

/-- The Weil differential attached to the pullback of $`\omega_2` along a separable isogeny is
nonzero. -/
theorem kaehlerDifferentialEquivWeilDifferentialOfSeparating_pullbackDifferential_ne_zero :
    letI := weilDifferentialSpaceModule W₁.isFunctionField
    ((kaehlerDifferentialEquivWeilDifferentialOfSeparating W₁.isFunctionField
        (isIntegrallyClosedIn_functionField W₁) (transcendental_genericX W₁)
        (φ.pullbackDifferential (invariantDifferential W₂)) :
          ↥(weilDifferentialSpace F W₁.FunctionField)) :
        Module.Dual F ↥(repartitionSpace F W₁.FunctionField)) ≠ 0 := by
  let _ := weilDifferentialSpaceModule W₁.isFunctionField
  rw [ne_eq, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
  exact (isSeparable_iff_pullbackDifferential_ne_zero φ).mp ‹_›

/-- *A separable isogeny pulls the invariant differential back to a differential with divisor zero*:
under the Kähler–Weil comparison determined by $`x`, $`\varphi^*\omega_2` is a Weil differential of
$`F(W_1) / F` with neither zeros nor poles. -/
@[simp]
theorem weilDifferentialDivisor_pullbackDifferential_invariantDifferential :
    letI := weilDifferentialSpaceModule W₁.isFunctionField
    weilDifferentialDivisor W₁.isFunctionField (isIntegrallyClosedIn_functionField W₁)
        (kaehlerDifferentialEquivWeilDifferentialOfSeparating W₁.isFunctionField
          (isIntegrallyClosedIn_functionField W₁) (transcendental_genericX W₁)
          (φ.pullbackDifferential (invariantDifferential W₂))).property
        (kaehlerDifferentialEquivWeilDifferentialOfSeparating_pullbackDifferential_ne_zero φ) =
      0 := by
  let _ := weilDifferentialSpaceModule W₁.isFunctionField
  have hex₁ := isIntegrallyClosedIn_functionField W₁
  have hex₂ := isIntegrallyClosedIn_functionField W₂
  -- View `F(W₁)` as an `F(W₂)`-algebra through `φ`; then `φ^*` is `KaehlerDifferential.map`.
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z :=
    RingHom.congr_fun (RingHom.algebraMap_toAlgebra φ.fieldPullback.toRingHom)
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  -- The comparison carries `φ^*ω₂` to the cotrace of `ω₂`, whose divisor is
  -- `Con (ω₂) + Diff(F(W₁)/F(W₂)) = 0`.
  have hcot := kaehlerDifferentialEquivWeilDifferentialOfSeparating_map W₂.isFunctionField
    W₁.isFunctionField hex₂ hex₁ (transcendental_genericX W₂) (transcendental_genericX W₁)
    (invariantDifferential W₂)
  rw [kaehlerDifferentialMap_eq_pullbackDifferential φ h] at hcot
  have hω₂ : kaehlerDifferentialEquivWeilDifferentialOfSeparating W₂.isFunctionField hex₂
      (transcendental_genericX W₂) (invariantDifferential W₂) ≠ 0 := by
    rw [ne_eq, LinearEquiv.map_eq_zero_iff]
    exact invariantDifferential_ne_zero W₂
  rw [weilDifferentialDivisor_congr _ _ (congrArg Subtype.val hcot) _ _ (Submodule.coe_mem _),
    weilDifferentialDivisor_weilDifferentialCotrace _ _ hex₂ hex₁ _ hω₂,
    weilDifferentialDivisor_invariantDifferential, map_zero, zero_add, different_eq_zero φ h]
  rwa [ne_eq, ZeroMemClass.coe_eq_zero, weilDifferentialCotrace_eq_zero_iff]

end Separable

/-- *An isogeny pulls the invariant differential back to a constant multiple* (Silverman, III.5):
$`\varphi^*\omega_2 = c \omega_1` for a unique constant $`c \in F`, where $`\omega_1` and
$`\omega_2` are the invariant differentials. By
{forward}`TauCeti.Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul`, the constant is
nonzero exactly when {lean}`φ` is separable. -/
theorem existsUnique_pullbackDifferential_invariantDifferential_eq_smul (φ : Isogeny W₁ W₂) :
    ∃! c : F, φ.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁ := by
  have := φ.isElliptic
  refine existsUnique_of_exists_of_unique ?_ fun c c' hc hc' ↦
    smul_left_injective F (invariantDifferential_ne_zero W₁) (hc.symm.trans hc')
  by_cases hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField
  swap
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    exact not_not.mp ((isSeparable_iff_pullbackDifferential_ne_zero φ).not.mp hsep)
  let _ := weilDifferentialSpaceModule W₁.isFunctionField
  have hex₁ := isIntegrallyClosedIn_functionField W₁
  -- Write `φ^*ω₂ = a ω₁` with `a ∈ F(W₁)`, necessarily nonzero.
  obtain ⟨a, ha, -⟩ := existsUnique_smul_invariantDifferential W₁
    (φ.pullbackDifferential (invariantDifferential W₂))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (isSeparable_iff_pullbackDifferential_ne_zero φ).mp hsep (by rw [← ha, zero_smul])
  -- Both `ω₁` and `φ^*ω₂ = a ω₁` have divisor zero, and `(a ω₁) = div a + (ω₁)`.
  have hcoe : repartitionDualMul W₁.isFunctionField a
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating W₁.isFunctionField hex₁
        (transcendental_genericX W₁) (invariantDifferential W₁)) =
      kaehlerDifferentialEquivWeilDifferentialOfSeparating W₁.isFunctionField hex₁
        (transcendental_genericX W₁) (φ.pullbackDifferential (invariantDifferential W₂)) := by
    rw [← coe_weilDifferentialSpaceModule_smul, ← map_smul, ha]
  have hdiv := (weilDifferentialDivisor_repartitionDualMul W₁.isFunctionField hex₁
    (kaehlerDifferentialEquivWeilDifferentialOfSeparating W₁.isFunctionField hex₁
      (transcendental_genericX W₁) (invariantDifferential W₁)).property
    (kaehlerDifferentialEquivWeilDifferentialOfSeparating_invariantDifferential_ne_zero W₁)
    (Units.mk0 a ha0)).symm.trans ((weilDifferentialDivisor_congr _ _ hcoe _ _ (Submodule.coe_mem _)
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating_pullbackDifferential_ne_zero φ)).trans
        (weilDifferentialDivisor_pullbackDifferential_invariantDifferential φ))
  rw [weilDifferentialDivisor_invariantDifferential W₁, add_zero] at hdiv
  -- So `a` has divisor zero, hence is a constant.
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff W₁.isFunctionField hex₁ _).mp hdiv
  rw [Units.val_mk0] at hc
  exact ⟨c, by rw [← ha, ← hc, algebraMap_smul]⟩

/-- *The constant is nonzero exactly when the isogeny is separable*: if
$`\varphi^*\omega_2 = c \omega_1` for a constant $`c \in F`, then {lean}`φ` is separable if and only
if $`c \ne 0`. -/
theorem isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul (φ : Isogeny W₁ W₂) {c : F}
    (hc : φ.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField ↔ c ≠ 0 := by
  have := φ.isElliptic
  rw [isSeparable_iff_pullbackDifferential_ne_zero, hc,
    smul_ne_zero_iff_left (invariantDifferential_ne_zero W₁)]

/-- *In characteristic zero the constant is nonzero*: every isogeny is separable, so if
$`\varphi^*\omega_2 = c \omega_1` then $`c \ne 0`. -/
theorem ne_zero_of_pullbackDifferential_eq_smul [CharZero F] (φ : Isogeny W₁ W₂) {c : F}
    (hc : φ.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁) :
    c ≠ 0 :=
  (isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ hc).mp inferInstance

variable [W₁.IsElliptic] in
/-- *A morphism pulls the invariant differential back to a constant multiple*: for every morphism
$`f : W_1 \to W_2`, $`f^*\omega_2 = c \omega_1` for a unique constant $`c \in F`, with $`c = 0` for
the zero morphism. -/
theorem Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul (f : Hom W₁ W₂) :
    ∃! c : F, f.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁ := by
  refine existsUnique_of_exists_of_unique ?_ fun c c' hc hc' ↦
    smul_left_injective F (invariantDifferential_ne_zero W₁) (hc.symm.trans hc')
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · exact ⟨0, by rw [Hom.pullbackDifferential_zero, LinearMap.zero_apply, zero_smul]⟩
  · rw [Hom.pullbackDifferential_ofIsogeny]
    exact (Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).exists

end TauCeti.Isogeny
