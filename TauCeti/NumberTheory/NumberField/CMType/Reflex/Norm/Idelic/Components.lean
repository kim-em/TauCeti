/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite and finite components of the idelic reflex norm

Let $`\Phi` be a CM type on a number field $`E` and $`k \subseteq \mathbb{C}` a number field
containing the reflex field. The idelic reflex norm $`\mathbb{A}_k^x \to \mathbb{A}_E^x`
({name}`TauCeti.CMType.idelicReflexNorm`) is the product of the reflex norm on infinite ideles
({name}`TauCeti.CMType.infiniteIdelicReflexNorm`) and the reflex norm on finite ideles
({name}`TauCeti.CMType.finiteIdelicReflexNorm`) along
$`\mathbb{A}_L = \mathbb{A}_{L,\infty} \times \mathbb{A}_{L,f}`, because the transported reflex norm
is natural in $`R` ({name}`TauCeti.CMType.reflexNormUnitsCongr_map`) and the base change of adeles
is the product of the base changes of infinite and finite adeles
({name}`TauCeti.GlobalNumberFields.fst_adeleBaseChangeAlgEquiv_ofCommRight`,
{name}`TauCeti.GlobalNumberFields.snd_adeleBaseChangeAlgEquiv_ofCommRight`).

## Main results

* {forward}`TauCeti.CMType.fst_idelicReflexNorm`: the infinite component of the idelic reflex norm
  is the reflex norm on infinite ideles of the infinite component.
* {forward}`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`: the finite component of the idelic
  reflex norm is the reflex norm on finite ideles of the finite component.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The infinite component of the idelic reflex norm.* The infinite component of $`N_{k,\Phi}(a)`
for an idele {lean}`a` of {lean}`k` is the reflex norm on infinite ideles of the infinite component
of {lean}`a`. -/
@[simp]
theorem fst_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E).1 =
      Φ.infiniteIdelicReflexNorm hk
        (Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) a) := by
  have h := reflexNormUnitsCongr_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ)
    (fK := MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))
    (fE := MonoidHom.fst (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E))
    (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))
    (fst_adeleBaseChangeAlgEquiv_ofCommRight ℚ k) (fst_adeleBaseChangeAlgEquiv_ofCommRight ℚ E) a
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, MonoidHom.coe_fst] at h
  rw [coe_idelicReflexNorm_apply, coe_infiniteIdelicReflexNorm_apply, h]

/-- *The finite component of the idelic reflex norm.* The finite component of $`N_{k,\Phi}(a)` for
an idele {lean}`a` of {lean}`k` is the reflex norm on finite ideles of the finite component of
{lean}`a`. -/
@[simp]
theorem toFiniteIdele_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (Φ.idelicReflexNorm hk a) =
      Φ.finiteIdelicReflexNorm hk (IdeleGroup.toFiniteIdele (𝓞 k) k a) := by
  have h := reflexNormUnitsCongr_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ)
    (fK := MonoidHom.snd (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))
    (fE := MonoidHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E))
    (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))
    (snd_adeleBaseChangeAlgEquiv_ofCommRight ℚ k) (snd_adeleBaseChangeAlgEquiv_ofCommRight ℚ E) a
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, MonoidHom.coe_snd,
    Units.coe_map, MonoidHom.coe_snd] at h
  ext1
  rw [IdeleGroup.coe_toFiniteIdele, coe_idelicReflexNorm_apply, coe_finiteIdelicReflexNorm_apply,
    IdeleGroup.coe_toFiniteIdele, h]

end CMType

end TauCeti
