/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# The idelic reflex norm of the complementary CM type

Let $`\Phi` be a CM type on a CM field $`E`, $`\iota\Phi` its complementary type, and
$`k \subseteq \mathbb{C}` a number field containing the reflex field $`E^* = (\iota\Phi)^*`. The
idelic reflex norms satisfy

$`N_{k,\iota\Phi}(a) = \iota_E(N_{k,\Phi}(a))` for $`a \in \mathbb{A}_k^x`,

where $`\iota_E` acts on $`\mathbb{A}_E` through the action of $`\operatorname{Aut}(E/\mathbb{Q})`
on the adeles ({name}`TauCeti.GlobalNumberFields.adeleGaloisAction`). This is the idelic form of the
identity $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}` in Milne's identity (b) (_Complex
Multiplication_, Remark 1.24(b), p.16): on $`\mathbb{A}_{\mathbb{Q}}`-points it is
{name}`TauCeti.CMType.reflexNormBaseChange_star_apply_complexConj`, and the base change of adeles
$`\mathbb{A}_{\mathbb{Q}} \otimes_{\mathbb{Q}} E \simeq \mathbb{A}_E` carries $`id \otimes \iota_E`
to the action of $`\iota_E` ({name}`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv_lTensor`).

Taking components ({name}`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`,
{name}`TauCeti.CMType.fst_idelicReflexNorm`), the identity holds separately on finite and on
infinite ideles, with $`\iota_E` acting on $`\mathbb{A}_{E,f}` by
{name}`TauCeti.GlobalNumberFields.finiteAdeleGaloisAction` and on $`\mathbb{A}_{E,\infty}` by
{name}`TauCeti.GlobalNumberFields.infiniteAdeleGaloisAction`.

## Main results

* {forward}`TauCeti.CMType.coe_idelicReflexNorm_star_apply`:
  $`N_{k,\iota\Phi}(a) = \iota_E(N_{k,\Phi}(a))` on ideles.
* {forward}`TauCeti.CMType.idelicReflexNorm_star`: the same as an identity of homomorphisms
  $`\mathbb{A}_k^x \to \mathbb{A}_E^x`.
* {forward}`TauCeti.CMType.coe_finiteIdelicReflexNorm_star_apply`,
  {forward}`TauCeti.CMType.finiteIdelicReflexNorm_star`:
  $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}` on finite ideles.
* {forward}`TauCeti.CMType.coe_infiniteIdelicReflexNorm_star_apply`,
  {forward}`TauCeti.CMType.infiniteIdelicReflexNorm_star`:
  $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}` on infinite ideles.

## References

* J. S. Milne, _Complex Multiplication_, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The idelic reflex norm of the complementary type.* For an idele $`a \in \mathbb{A}_k^x`,
$`N_{k,\iota\Phi}(a)` is the image of $`N_{k,\Phi}(a)` under complex conjugation $`\iota_E` acting
on $`\mathbb{A}_E`. -/
theorem coe_idelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    ((star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) a : AdeleRing (𝓞 E) E) =
      adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.idelicReflexNorm hk a) := by
  rw [coe_idelicReflexNorm_apply, coe_idelicReflexNorm_apply,
    reflexNormBaseChange_star_apply_complexConj Φ hk, complexConjBaseChange_def]
  exact adeleBaseChangeAlgEquiv_ofCommRight_map ℚ E _ _

/-- *The idelic reflex norm of the complementary type*, as homomorphisms
$`\mathbb{A}_k^x \to \mathbb{A}_E^x`: $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}`. -/
theorem idelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (adeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.idelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_idelicReflexNorm_star_apply Φ hk a)

/-- *The finite idelic reflex norm of the complementary type.* For a finite idele
$`a \in \mathbb{A}_{k,f}^x`, $`N_{k,\iota\Phi}(a)` is the image of $`N_{k,\Phi}(a)` under complex
conjugation $`\iota_E` acting on $`\mathbb{A}_{E,f}`. -/
theorem coe_finiteIdelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    ((star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) a : FiniteAdeleRing (𝓞 E) E) =
      finiteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.finiteIdelicReflexNorm hk a) := by
  set b := IdeleGroup.ofFiniteIdele (𝓞 k) k a
  have hb : IdeleGroup.toFiniteIdele (𝓞 k) k b = a := IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ a
  have h₁ := toFiniteIdele_idelicReflexNorm Φ hk b
  have h₂ := toFiniteIdele_idelicReflexNorm (star Φ) (reflexField_star Φ ▸ hk) b
  rw [hb] at h₁ h₂
  rw [← h₁, ← h₂, IdeleGroup.coe_toFiniteIdele, IdeleGroup.coe_toFiniteIdele,
    ← adeleGaloisAction_snd]
  -- The finite component of the idelic identity at `b = (1, a)`.
  exact congrArg Prod.snd (coe_idelicReflexNorm_star_apply Φ hk b)

/-- *The finite idelic reflex norm of the complementary type*, as homomorphisms
$`\mathbb{A}_{k,f}^x \to \mathbb{A}_{E,f}^x`: $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}`. -/
theorem finiteIdelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (finiteAdeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.finiteIdelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_finiteIdelicReflexNorm_star_apply Φ hk a)

/-- *The infinite idelic reflex norm of the complementary type.* For an infinite idele
$`a \in \mathbb{A}_{k,\infty}^x`, $`N_{k,\iota\Phi}(a)` is the image of $`N_{k,\Phi}(a)` under
complex conjugation $`\iota_E` acting on $`\mathbb{A}_{E,\infty}`. -/
theorem coe_infiniteIdelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (InfiniteAdeleRing k)ˣ) :
    ((star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) a : InfiniteAdeleRing E) =
      infiniteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.infiniteIdelicReflexNorm hk a) := by
  set b := IdeleGroup.ofInfiniteIdele (𝓞 k) k a
  have hb : Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) b = a :=
    Units.ext (by simp [b])
  have h := congrArg (fun x : AdeleRing (𝓞 E) E ↦ x.1)
    (coe_idelicReflexNorm_star_apply Φ hk b)
  rw [adeleGaloisAction_fst, fst_idelicReflexNorm, fst_idelicReflexNorm, hb] at h
  exact h

/-- *The infinite idelic reflex norm of the complementary type*, as homomorphisms
$`\mathbb{A}_{k,\infty}^x \to \mathbb{A}_{E,\infty}^x`:
$`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}`. -/
theorem infiniteIdelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (infiniteAdeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.infiniteIdelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_infiniteIdelicReflexNorm_star_apply Φ hk a)

end CMType

end TauCeti
