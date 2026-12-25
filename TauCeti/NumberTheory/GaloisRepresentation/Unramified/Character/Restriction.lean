/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Character.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified Galois characters on the Weil group and on finite extensions

Let $`K` be a nonarchimedean local field and $`\lambda(\alpha) : G_K \to M` the unramified character
attached to $`\alpha`, defined when $`n \mapsto \alpha^n` extends continuously to
$`\hat{\mathbb{Z}}` ({name}`TauCeti.GaloisRep.unramifiedCharacter`). This file compares
$`\lambda(\alpha)` with two related characters.

* *The Weil group.* Composed with $`W_K \to G_K`, the Galois character $`\lambda(\alpha)` is the
  unramified Weil character $`w \mapsto \alpha^{\deg w}`
  ({name}`TauCeti.GaloisRep.weilUnramifiedCharacter`), which is defined for every $`\alpha`.
* *Restriction.* For Hausdorff $`M` and a finite extension $`L/K` of residue degree $`f = f(L/K)`,
  with $`L` in the same universe as $`K` and embedded in a separable closure of $`K`, the
  restriction of $`\lambda(\alpha)` to $`G_L` is the unramified character $`\lambda(\alpha^f)` of
  $`L`: an arithmetic Frobenius lift of $`L` acts on $`K^{ur}` as the $`f`-th power of the
  arithmetic Frobenius of $`K`.

## Main results

* {forward}`TauCeti.GaloisRep.unramifiedCharacter_comp_weilToAbsolute`:
  $`\lambda(\alpha) \circ (W_K \to G_K)` is the unramified Weil character of $`\alpha`.
* {forward}`TauCeti.GaloisRep.unramifiedCharacter_apply_absoluteGaloisGroupExtend_of_isArithFrobeniusLift`:
  $`\lambda(\alpha)` takes the value $`\alpha^f` at the image in $`G_K` of an arithmetic Frobenius
  lift of $`L`.
* {forward}`TauCeti.GaloisRep.unramifiedCharacter_comp_continuousAbsoluteGaloisGroupExtend`: for
  Hausdorff $`M` and $`L` in the same universe as $`K`, the restriction of $`\lambda(\alpha)` to
  $`G_L` is $`\lambda(\alpha^f)`; {name}`TauCeti.zHat.exists_hom_gen_pow` supplies the hypothesis
  for $`\alpha^f`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §2, p. 807.
-/

public section

noncomputable section

open ValuativeRel TauCeti.ClassFieldTheory

namespace TauCeti

universe u v

namespace GaloisRep

section Weil

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G : Type v} [Group G] [TopologicalSpace G]

/-- *The Galois and Weil unramified characters agree.* For {lean}`α` such that $`n \mapsto \alpha^n`
extends continuously to $`\hat{\mathbb{Z}}`, the unramified Galois character $`\lambda(\alpha)`
composed with $`W_K \to G_K` is the unramified Weil character $`w \mapsto \alpha^{\deg w}`. -/
@[simp]
theorem unramifiedCharacter_comp_weilToAbsolute (α : G)
    (hα : ∃ ψ : zHat.{u} →ₜ* G, ψ zHat.gen = α) :
    (unramifiedCharacter K α hα).comp ⟨weilToAbsolute K, continuous_weilToAbsolute K⟩ =
      weilUnramifiedCharacter K α := by
  obtain ⟨w₀, hw₀⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  refine ContinuousMonoidHom.toMonoidHom_injective <| eq_weilUnramifiedCharacter α _
    (fun w hw ↦ ?_) hw₀ ?_
  · simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coe_mk]
    exact unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hw
  · simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coe_mk]
    exact unramifiedCharacter_apply_of_isArithFrobeniusLift α hα hw₀

/-- The value of the unramified Galois character $`\lambda(\alpha)` at the image of $`w \in W_K` is
$`\alpha^{\deg w}`. -/
@[simp]
theorem unramifiedCharacter_apply_weilToAbsolute (α : G)
    (hα : ∃ ψ : zHat.{u} →ₜ* G, ψ zHat.gen = α) (w : WeilGroup K) :
    unramifiedCharacter K α hα (weilToAbsolute K w) = α ^ (weilDegree K w).toAdd := by
  rw [← weilUnramifiedCharacter_apply, ← unramifiedCharacter_comp_weilToAbsolute α hα,
    ContinuousMonoidHom.comp_toFun]
  simp only [ContinuousMonoidHom.coe_mk]

end Weil

section Restriction

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {M : Type v} [Monoid M] [TopologicalSpace M]

section FrobeniusValue

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- *Frobenius of {lean}`L` on an unramified character of {lean}`K`.* The unramified character
$`\lambda(\alpha)` of {lean}`K` takes the value $`\alpha^f`, where $`f = f(L/K)`, at the image in
$`G_K` of an arithmetic Frobenius lift of {lean}`L`. -/
theorem unramifiedCharacter_apply_absoluteGaloisGroupExtend_of_isArithFrobeniusLift
    (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    {τ : Field.absoluteGaloisGroup L} (hτ : IsArithFrobeniusLift L τ) :
    unramifiedCharacter K α hα (absoluteGaloisGroupExtend K L ι τ) = α ^ inertiaDegree K L :=
  unramifiedCharacter_apply_of_unramifiedZHatHom_eq_gen_pow α hα
    (hτ.unramifiedZHatHom_absoluteGaloisGroupExtend ι)

end FrobeniusValue

/- `L` shares the universe of `K` here: `λ(α ^ f)` is built from a continuous homomorphism on the
same `ℤ̂` as `λ(α)`. -/
variable {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- *Restriction of unramified characters.* For Hausdorff {lean}`M` and a finite extension $`L/K` of
residue degree $`f = f(L/K)`, the restriction of the unramified character $`\lambda(\alpha)` of
{lean}`K` to $`G_L` is the unramified character $`\lambda(\alpha^f)` of {lean}`L`;
{name}`zHat.exists_hom_gen_pow` supplies the hypothesis for $`\alpha^f`. -/
theorem unramifiedCharacter_comp_continuousAbsoluteGaloisGroupExtend [T2Space M] (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    (unramifiedCharacter K α hα).comp (continuousAbsoluteGaloisGroupExtend K L ι) =
      unramifiedCharacter L (α ^ inertiaDegree K L)
        (zHat.exists_hom_gen_pow hα (inertiaDegree K L)) :=
  eq_unramifiedCharacter _ _ _
    (fun τ hτ ↦ by
      rw [ContinuousMonoidHom.comp_toFun, continuousAbsoluteGaloisGroupExtend_apply]
      exact unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα
        ((absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hτ))
    (isArithFrobeniusLift_arithFrobLift L)
    (by
      rw [ContinuousMonoidHom.comp_toFun, continuousAbsoluteGaloisGroupExtend_apply]
      exact unramifiedCharacter_apply_absoluteGaloisGroupExtend_of_isArithFrobeniusLift ι α hα
        (isArithFrobeniusLift_arithFrobLift L))

end Restriction

end GaloisRep

end TauCeti
