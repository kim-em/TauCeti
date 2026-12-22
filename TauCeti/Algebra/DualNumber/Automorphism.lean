/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.Algebra.TrivSqZeroExt.MapEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of the dual numbers

Let $`R` be a commutative semiring. An $`R`-algebra endomorphism $`f` of the dual numbers
$`R[\varepsilon]` sends $`\varepsilon` to an element $`a + b \cdot \varepsilon` squaring to zero,
that is, with $`a^2 = 0` and $`2 \cdot a \cdot b = 0`. For an automorphism $`\varphi` the
coefficient $`b` is a unit over every $`R`, because applying $`\varphi` to
$`\varphi^{-1}(\varepsilon)` supplies an inverse coefficient; so $`a^2 = 0` and $`2 \cdot a = 0`.
Since an algebra map out of $`R[\varepsilon]` is determined by its value on $`\varepsilon`, the
automorphism $`\varphi` is $`\varepsilon \mapsto u \cdot \varepsilon` for a unit $`u`, that is,
{name}`LinearEquiv.trivSqZeroExtCongr` of $`e` for a linear automorphism $`e` of $`R`, exactly when
$`a = 0` ({forward}`AlgEquiv.exists_trivSqZeroExtCongr_eq_iff`). When $`R` has no nonzero $`a` with
$`a^2 = 0` and $`2 \cdot a = 0` — for instance when $`R` is reduced, or when $`2` is invertible in
$`R` — this always holds, and {forward}`TauCeti.DualNumber.linearEquivEquivAlgEquiv` is a group
isomorphism from the group of $`R`-linear automorphisms of $`R` to the group of $`R`-algebra
automorphisms of $`R[\varepsilon]`.

The hypothesis is also necessary: if $`a \ne 0` satisfies $`a^2 = 0` and $`2 \cdot a = 0`, then
$`\varepsilon \mapsto a + \varepsilon` defines an automorphism of $`R[\varepsilon]` (with inverse
$`\varepsilon \mapsto -a + \varepsilon` when $`R` is a ring, since
$`(a + \varepsilon)^2 = a^2 + 2 \cdot a \cdot \varepsilon = 0`) that does not preserve the line
$`R \cdot \varepsilon`. For instance, $`a = \delta` over $`R = \mathbb{F}_2[\delta]/(\delta^2)`.

## Main results

* {forward}`AlgEquiv.isUnit_snd_apply_eps`: for an automorphism, the coefficient of $`\varepsilon`
  in the image of $`\varepsilon` is a unit.
* {forward}`AlgEquiv.exists_trivSqZeroExtCongr_eq_iff`: an automorphism is
  $`\varepsilon \mapsto u \cdot \varepsilon` for a unit $`u` exactly when the image of
  $`\varepsilon` has zero $`R`-component.
* {forward}`TauCeti.DualNumber.linearEquivEquivAlgEquiv`: the automorphism group of
  $`R[\varepsilon]` is the group of linear automorphisms of $`R`, acting on the coefficient of
  $`\varepsilon`.
-/

public section

open DualNumber TrivSqZeroExt

variable {R : Type*} [CommSemiring R]

namespace AlgEquiv

/-- An automorphism of the dual numbers multiplies $`\varepsilon`, up to an {lean}`R`-component, by
a unit. -/
theorem isUnit_snd_apply_eps (φ : R[ε] ≃ₐ[R] R[ε]) : IsUnit (φ ε).snd :=
  -- Applying `φ` to `φ.symm ε` gives back `ε`, whose `ε`-coefficient is `1`.
  IsUnit.of_mul_eq_one (φ.symm ε).snd <| (mul_comm _ _).trans <|
    (DualNumber.snd_apply_eq_snd_mul_snd_apply_eps φ (φ.symm ε)).symm.trans <| by
      rw [φ.apply_symm_apply, snd_eps]

/-- An automorphism {lean}`φ` of the dual numbers is {name}`LinearEquiv.trivSqZeroExtCongr` of $`e`
for a linear automorphism $`e` of {lean}`R`, that is, $`\varepsilon \mapsto u \cdot \varepsilon` for
a unit $`u`, exactly when {lean}`φ ε` has zero {lean}`R`-component. -/
theorem exists_trivSqZeroExtCongr_eq_iff (φ : R[ε] ≃ₐ[R] R[ε]) :
    (∃ e : R ≃ₗ[R] R, e.trivSqZeroExtCongr = φ) ↔ (φ ε).fst = 0 := by
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ by simp, fun h ↦ ?_⟩
  -- The multiplication by the unit `(φ ε).snd` sends `ε` to `(φ ε).snd • ε = φ ε`.
  obtain ⟨u, hu⟩ := φ.isUnit_snd_apply_eps
  refine ⟨DistribMulAction.toLinearEquiv R R u,
    coe_toAlgHom_injective <| DualNumber.algHom_ext <| TrivSqZeroExt.ext ?_ ?_⟩
  · simp [h, Units.smul_def]
  · simp [← hu, Units.smul_def]

end AlgEquiv

namespace TauCeti.DualNumber

/-- If {lean}`R` has no nonzero $`a` with $`a^2 = 0` and $`2 \cdot a = 0`, for instance if {lean}`R`
is reduced or $`2` is invertible in {lean}`R`, then an automorphism of the dual numbers sends
$`\varepsilon` to an element with zero {lean}`R`-component. -/
theorem fst_algEquiv_apply_eps_eq_zero (hR : ∀ a : R, a ^ 2 = 0 → 2 * a = 0 → a = 0)
    (φ : R[ε] ≃ₐ[R] R[ε]) : (φ ε).fst = 0 := by
  -- Write `φ ε = a + b • ε`; then `(φ ε) ^ 2 = 0` gives `a ^ 2 = 0` and `2 * a * b = 0`.
  have h : φ ε * φ ε = 0 := by rw [← map_mul, eps_mul_eps, map_zero]
  refine hR _ ?_ (φ.isUnit_snd_apply_eps.mul_left_eq_zero.mp ?_)
  · rw [pow_two, ← fst_mul, h, fst_zero]
  · calc 2 * (φ ε).fst * (φ ε).snd = (φ ε).fst * (φ ε).snd + (φ ε).snd * (φ ε).fst := by ring
      _ = 0 := by simpa [DualNumber.snd_mul] using congrArg snd h

/-- *The automorphisms of the dual numbers.* If {lean}`R` has no nonzero $`a` with $`a^2 = 0` and
$`2 \cdot a = 0`, for instance if {lean}`R` is reduced or $`2` is invertible in {lean}`R`, then
every {lean}`R`-algebra automorphism $`\varphi` of $`R[\varepsilon]` is
{name}`LinearEquiv.trivSqZeroExtCongr` of $`e` for a unique linear automorphism $`e` of {lean}`R`,
namely the multiplication by the unit $`\operatorname{snd}(\varphi(\varepsilon))`; composition
corresponds to composition. -/
noncomputable def linearEquivEquivAlgEquiv (hR : ∀ a : R, a ^ 2 = 0 → 2 * a = 0 → a = 0) :
    (R ≃ₗ[R] R) ≃* (R[ε] ≃ₐ[R] R[ε]) :=
  MulEquiv.ofBijective (TrivSqZeroExt.congrHom R R) <| by
    rw [TrivSqZeroExt.coe_congrHom]
    exact ⟨LinearEquiv.trivSqZeroExtCongr_injective, fun φ ↦
      φ.exists_trivSqZeroExtCongr_eq_iff.mpr (fst_algEquiv_apply_eps_eq_zero hR φ)⟩

@[simp]
theorem linearEquivEquivAlgEquiv_apply (hR : ∀ a : R, a ^ 2 = 0 → 2 * a = 0 → a = 0)
    (e : R ≃ₗ[R] R) : linearEquivEquivAlgEquiv hR e = e.trivSqZeroExtCongr := by
  rw [linearEquivEquivAlgEquiv, MulEquiv.ofBijective_apply, TrivSqZeroExt.coe_congrHom]

/-- The linear automorphism of {lean}`R` attached to an automorphism {lean}`φ` of $`R[\varepsilon]`
is the multiplication by the $`\varepsilon`-coefficient of {lean}`φ ε`. -/
@[simp]
theorem linearEquivEquivAlgEquiv_symm_apply_apply (hR : ∀ a : R, a ^ 2 = 0 → 2 * a = 0 → a = 0)
    (φ : R[ε] ≃ₐ[R] R[ε]) (r : R) : (linearEquivEquivAlgEquiv hR).symm φ r = r * (φ ε).snd := by
  obtain ⟨e, rfl⟩ := (linearEquivEquivAlgEquiv hR).surjective φ
  -- A linear endomorphism of `R` is the multiplication by its value at `1`.
  rw [MulEquiv.symm_apply_apply]
  simpa using e.map_smul r 1

end TauCeti.DualNumber
