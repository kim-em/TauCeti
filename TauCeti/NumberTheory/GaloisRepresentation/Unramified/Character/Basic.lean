/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified Galois characters

Let $`K` be a nonarchimedean local field, and let
$`\operatorname{unramifiedZHatHom}(K) : G_K \to \hat{\mathbb{Z}}` be the continuous surjection with
kernel the inertia subgroup $`I_K` that sends every arithmetic Frobenius lift to the generator
{name (full := TauCeti.zHat.gen)}`zHat.gen`.

For an element $`\alpha` of a topological monoid $`M` such that $`n \mapsto \alpha^n` extends to a
continuous homomorphism $`\psi : \hat{\mathbb{Z}} \to M`, the *unramified character*
$`\lambda(\alpha) = \psi \circ (G_K \to \hat{\mathbb{Z}})` is trivial on $`I_K` and sends every
arithmetic Frobenius lift to $`\alpha` ({forward}`TauCeti.GaloisRep.unramifiedCharacter`). When $`M`
is Hausdorff it is the only continuous character with these two properties
({forward}`TauCeti.GaloisRep.eq_unramifiedCharacter`), so it does not depend on the choice of
$`\psi`, and $`\lambda(\alpha\beta) = \lambda(\alpha) \lambda(\beta)` in a commutative Hausdorff
monoid ({forward}`TauCeti.GaloisRep.unramifiedCharacter_mul`). The geometric variant is
$`\sigma \mapsto \lambda(\alpha)(\sigma^{-1})`, which sends every arithmetic Frobenius lift to
$`\alpha^{-1}` ({forward}`TauCeti.GaloisRep.unramifiedCharacter_apply_inv_of_isArithFrobeniusLift`).

## Main definitions

* {forward}`TauCeti.GaloisRep.unramifiedCharacter`: the unramified character attached to $`\alpha`,
  given that $`n \mapsto \alpha^n` extends continuously to $`\hat{\mathbb{Z}}`.

## Main results

* {forward}`TauCeti.GaloisRep.unramifiedCharacter_apply_of_mem_inertiaSubgroup`,
  {forward}`TauCeti.GaloisRep.unramifiedCharacter_apply_of_isArithFrobeniusLift`: $`\lambda(\alpha)`
  is trivial on inertia and sends Frobenius lifts to $`\alpha`.
* {forward}`TauCeti.GaloisRep.unramifiedCharacter_apply_of_unramifiedZHatHom_eq_gen_pow`:
  $`\lambda(\alpha)` is $`\alpha^n` wherever the unramified projection to $`\hat{\mathbb{Z}}` is
  {forward_lean (ns := TauCeti.GaloisRep)}`zHat.gen ^ n`.
* {forward}`TauCeti.GaloisRep.eq_unramifiedCharacter`: uniqueness given the value at one Frobenius
  lift.
* {forward}`TauCeti.GaloisRep.exists_eq_unramifiedCharacter_iff`: for Hausdorff $`M`, a continuous
  character of $`G_K` is unramified exactly when it is trivial on inertia.
* {forward}`TauCeti.GaloisRep.unramifiedCharacter_eq_comp`,
  {forward}`TauCeti.GaloisRep.unramifiedCharacter_apply`: for Hausdorff $`M`, $`\lambda(\alpha)` is
  any continuous extension $`\psi : \hat{\mathbb{Z}} \to M` of $`n \mapsto \alpha^n` composed with
  $`G_K \to \hat{\mathbb{Z}}`.
* {forward}`TauCeti.GaloisRep.unramifiedCharacter_one`,
  {forward}`TauCeti.GaloisRep.unramifiedCharacter_mul`: $`\lambda(1) = 1` and
  $`\lambda(\alpha\beta) = \lambda(\alpha) \lambda(\beta)`; {name}`TauCeti.zHat.exists_hom_gen_mul`
  supplies the hypothesis for $`\alpha\beta`.
* {forward}`TauCeti.GaloisRep.comp_unramifiedCharacter`: coefficient change along a continuous
  homomorphism $`f : M \to N` sends $`\lambda(\alpha)` to $`\lambda(f(\alpha))`;
  {name}`TauCeti.zHat.exists_hom_gen_map` supplies the hypothesis for $`f \alpha`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §2, p. 807.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

namespace GaloisRep

universe u v w

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {M : Type v} [Monoid M] [TopologicalSpace M]

/-- *The unramified character* $`\lambda(\alpha) : G_K \to M` attached to $`\alpha \in M`, given
that $`n \mapsto \alpha^n` extends to a continuous homomorphism $`\hat{\mathbb{Z}} \to M`: such an
extension composed with the unramified projection $`G_K \to \hat{\mathbb{Z}}`. It is trivial on
inertia and sends arithmetic Frobenius lifts to {lean}`α`; for Hausdorff {lean}`M` it does not
depend on the chosen extension ({forward}`eq_unramifiedCharacter`). -/
def unramifiedCharacter (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    Field.absoluteGaloisGroup K →ₜ* M :=
  hα.choose.comp (unramifiedZHatHom K)

variable {K}

/-- The unramified character is trivial on the inertia subgroup. -/
theorem unramifiedCharacter_apply_of_mem_inertiaSubgroup (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ inertiaSubgroup K) : unramifiedCharacter K α hα σ = 1 := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun, unramifiedZHatHom_eq_one_iff.2 hσ,
    map_one]

/-- The unramified character sends every arithmetic Frobenius lift to {lean}`α`. -/
theorem unramifiedCharacter_apply_of_isArithFrobeniusLift (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) : unramifiedCharacter K α hα σ = α := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun,
    unramifiedZHatHom_apply_of_isArithFrobeniusLift hσ, hα.choose_spec]

/-- The unramified character takes the value $`\alpha^n` wherever the unramified projection to
$`\hat{\mathbb{Z}}` is {lean}`zHat.gen ^ n`. -/
theorem unramifiedCharacter_apply_of_unramifiedZHatHom_eq_gen_pow (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K} {n : ℕ}
    (hσ : unramifiedZHatHom K σ = zHat.gen ^ n) : unramifiedCharacter K α hα σ = α ^ n := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun, hσ, map_pow, hα.choose_spec]

/-- The unramified character at the chosen Frobenius lift {lean}`arithFrobLift K` is {lean}`α`. -/
@[simp]
theorem unramifiedCharacter_apply_arithFrobLift (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    unramifiedCharacter K α hα (arithFrobLift K) = α :=
  unramifiedCharacter_apply_of_isArithFrobeniusLift α hα (isArithFrobeniusLift_arithFrobLift K)

/-- *The geometric variant*: an arithmetic Frobenius lift {lean}`σ` has
$`\lambda(\alpha)(\sigma^{-1}) = \alpha^{-1}`. -/
theorem unramifiedCharacter_apply_inv_of_isArithFrobeniusLift {G : Type v} [Group G]
    [TopologicalSpace G] (α : G) (hα : ∃ ψ : zHat.{u} →ₜ* G, ψ zHat.gen = α)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) :
    unramifiedCharacter K α hα σ⁻¹ = α⁻¹ := by
  rw [map_inv, unramifiedCharacter_apply_of_isArithFrobeniusLift α hα hσ]

/-- *Uniqueness of unramified characters.* For Hausdorff {lean}`M`, a continuous character trivial
on inertia that sends one arithmetic Frobenius lift to {lean}`α` is the unramified character
$`\lambda(\alpha)`.
-/
theorem eq_unramifiedCharacter [T2Space M] (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (χ : Field.absoluteGaloisGroup K →ₜ* M) (hχ : ∀ σ ∈ inertiaSubgroup K, χ σ = 1)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) (hχσ : χ σ = α) :
    χ = unramifiedCharacter K α hα := by
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_unramifiedZHatHom χ hχ
  have : ψ = hα.choose := zHat.hom_ext (by
    rw [hα.choose_spec, ← hχσ, ContinuousMonoidHom.comp_toFun,
      unramifiedZHatHom_apply_of_isArithFrobeniusLift hσ])
  rw [unramifiedCharacter, this]

/-- For Hausdorff {lean}`M`, a continuous character of $`G_K` is unramified, that is of the form
$`\lambda(\alpha)`, exactly when it is trivial on inertia. -/
theorem exists_eq_unramifiedCharacter_iff [T2Space M] {χ : Field.absoluteGaloisGroup K →ₜ* M} :
    (∃ (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α), χ = unramifiedCharacter K α hα) ↔
      ∀ σ ∈ inertiaSubgroup K, χ σ = 1 := by
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩ σ hσ
    exact unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ
  · obtain ⟨ψ, hψ⟩ := exists_eq_comp_unramifiedZHatHom χ hχ
    have hα : ψ zHat.gen = χ (arithFrobLift K) := by
      rw [hψ, ContinuousMonoidHom.comp_toFun, unramifiedZHatHom_arithFrobLift]
    exact ⟨_, ⟨ψ, hα⟩, eq_unramifiedCharacter _ _ χ hχ (isArithFrobeniusLift_arithFrobLift K) rfl⟩

/-- For Hausdorff {lean}`M`, the unramified character $`\lambda(\alpha)` is any continuous extension
$`\psi : \hat{\mathbb{Z}} \to M` of $`n \mapsto \alpha^n` composed with the unramified projection
$`G_K \to \hat{\mathbb{Z}}`. -/
theorem unramifiedCharacter_eq_comp [T2Space M] {α : M} (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (ψ : zHat.{u} →ₜ* M) (hψ : ψ zHat.gen = α) :
    unramifiedCharacter K α hα = ψ.comp (unramifiedZHatHom K) := by
  rw [unramifiedCharacter, zHat.hom_ext (hα.choose_spec.trans hψ.symm)]

/-- For Hausdorff {lean}`M`, the value of $`\lambda(\alpha)` at {lean}`σ` is {lean}`ψ` applied to
the unramified projection of {lean}`σ`, for any continuous extension
$`\psi : \hat{\mathbb{Z}} \to M` of $`n \mapsto \alpha^n`. -/
theorem unramifiedCharacter_apply [T2Space M] {α : M} (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (ψ : zHat.{u} →ₜ* M) (hψ : ψ zHat.gen = α) (σ : Field.absoluteGaloisGroup K) :
    unramifiedCharacter K α hα σ = ψ (unramifiedZHatHom K σ) := by
  rw [unramifiedCharacter_eq_comp hα ψ hψ, ContinuousMonoidHom.comp_toFun]

variable (K) in
/-- $`\lambda(1) = 1`. -/
@[simp]
theorem unramifiedCharacter_one [T2Space M] (h : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = 1) :
    unramifiedCharacter K (1 : M) h = 1 :=
  (eq_unramifiedCharacter 1 h 1 (fun _ _ ↦ one_apply ..)
    (isArithFrobeniusLift_arithFrobLift K) (one_apply ..)).symm

/-- $`\lambda(\alpha\beta) = \lambda(\alpha) \lambda(\beta)` for {lean}`α` and {lean}`β` in a
commutative Hausdorff topological monoid.
-/
theorem unramifiedCharacter_mul {N : Type v} [CommMonoid N] [TopologicalSpace N]
    [ContinuousMul N] [T2Space N] (α β : N) (hα : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = α)
    (hβ : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = β)
    (hαβ : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = α * β) :
    unramifiedCharacter K (α * β) hαβ = unramifiedCharacter K α hα * unramifiedCharacter K β hβ :=
  (eq_unramifiedCharacter (α * β) hαβ _
    (fun _ hσ ↦ by
      rw [mul_apply, unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ,
        unramifiedCharacter_apply_of_mem_inertiaSubgroup β hβ hσ, one_mul])
    (isArithFrobeniusLift_arithFrobLift K) (by simp)).symm

/-- *Coefficient change*: a continuous homomorphism $`f : M \to N` to a Hausdorff monoid sends
$`\lambda(\alpha)` to $`\lambda(f(\alpha))`; {name}`zHat.exists_hom_gen_map` supplies the hypothesis
for {lean}`f α`. -/
@[simp]
theorem comp_unramifiedCharacter {N : Type w} [Monoid N] [TopologicalSpace N] [T2Space N]
    (f : M →ₜ* N) (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    f.comp (unramifiedCharacter K α hα) =
      unramifiedCharacter K (f α) (zHat.exists_hom_gen_map f hα) :=
  eq_unramifiedCharacter (f α) _ _
    (fun _ hσ ↦ by
      rw [ContinuousMonoidHom.comp_toFun,
        unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ, map_one])
    (isArithFrobeniusLift_arithFrobLift K) (by simp)

end GaloisRep

end TauCeti
