/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IdelicSubtorus
public import TauCeti.NumberTheory.NumberField.CMField.Subtorus
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# The idelic points of the CM subtorus as its $`\mathbb{A}_{\mathbb{Q}}`-points

Let $`E` be a CM field with complex conjugation $`\iota_E`. The $`R`-points of the subtorus
$`x \iota_E(x) \in \mathbb{G}_m` of $`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m` are
$`\operatorname{cmSubtorusUnits}(E, R) \subseteq (E \otimes_{\mathbb{Q}} R)^\times`, and its idelic
points are $`\operatorname{ideleCMSubtorus}(E) \subseteq \mathbb{A}_E^\times`. This file shows that
the base change of adeles $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}} \simeq \mathbb{A}_E`
({name}`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`, with its tensor factors swapped)
carries the first, at $`R = \mathbb{A}_{\mathbb{Q}}`, onto the second: it carries
$`\iota_E \otimes id` to the action of $`\iota_E` on $`\mathbb{A}_E`, and $`1 \otimes r` to the
extension of $`r \in \mathbb{A}_{\mathbb{Q}}`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange`:
  the base change of adeles carries $`\iota_E \otimes id` to the action of $`\iota_E` on
  $`\mathbb{A}_E`.
* {forward}`TauCeti.GlobalNumberFields.units_map_mem_ideleCMSubtorus_iff`: a unit of
  $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}}` lies in
  $`\operatorname{cmSubtorusUnits}(E, \mathbb{A}_{\mathbb{Q}})` iff its image in $`\mathbb{A}_E^x`
  lies in $`\operatorname{ideleCMSubtorus}(E)`.
* {forward}`TauCeti.GlobalNumberFields.map_cmSubtorusUnits_eq_ideleCMSubtorus`: the image of
  $`\operatorname{cmSubtorusUnits}(E, \mathbb{A}_{\mathbb{Q}})` in $`\mathbb{A}_E^x` is
  $`\operatorname{ideleCMSubtorus}(E)`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The base change of adeles $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}} \simeq \mathbb{A}_E`
carries $`\iota_E \otimes id` to the action of complex conjugation $`\iota_E` on $`\mathbb{A}_E`. -/
theorem adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange
    (y : E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) :
    (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (complexConjBaseChange E (AdeleRing (𝓞 ℚ) ℚ) y) =
      adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E) y) := by
  rw [complexConjBaseChange_def]
  exact adeleBaseChangeAlgEquiv_ofCommRight_map ℚ E _ y

/-- *The idelic points of the CM subtorus are its $`\mathbb{A}_{\mathbb{Q}}`-points.* A unit
{lean}`x` of $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}}` lies in
$`\operatorname{cmSubtorusUnits}(E, \mathbb{A}_{\mathbb{Q}})` iff its image under the base change of
adeles $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}} \simeq \mathbb{A}_E` lies in
{lean}`ideleCMSubtorus E`. -/
theorem units_map_mem_ideleCMSubtorus_iff {x : (E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ)ˣ} :
    Units.map ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ E) : E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ →* AdeleRing (𝓞 E) E)
        x ∈ ideleCMSubtorus E ↔
      x ∈ cmSubtorusUnits E (AdeleRing (𝓞 ℚ) ℚ) := by
  set e := (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
  rw [mem_ideleCMSubtorus, mem_cmSubtorusUnits]
  refine exists_congr fun r ↦ ?_
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← e.injective.eq_iff, map_mul,
    adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange,
    adeleBaseChangeAlgEquiv_ofCommRight_one_tmul, coe_ideleExtension]

/-- *The idelic points of the CM subtorus are its $`\mathbb{A}_{\mathbb{Q}}`-points.* The base
change of adeles $`E \otimes_{\mathbb{Q}} \mathbb{A}_{\mathbb{Q}} \simeq \mathbb{A}_E` maps
$`\operatorname{cmSubtorusUnits}(E, \mathbb{A}_{\mathbb{Q}})` onto {lean}`ideleCMSubtorus E`. -/
theorem map_cmSubtorusUnits_eq_ideleCMSubtorus :
    (cmSubtorusUnits E (AdeleRing (𝓞 ℚ) ℚ)).map
        (Units.map ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
          (adeleBaseChangeAlgEquiv_one_tmul ℚ E) :
            E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ →* AdeleRing (𝓞 E) E)) =
      ideleCMSubtorus E := by
  set e := (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
  ext y
  have hy' : Units.map (e : _ →* AdeleRing (𝓞 E) E)
      (Units.map (e.symm : AdeleRing (𝓞 E) E →* E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) y) = y :=
    Units.ext <| by simp
  refine ⟨?_, fun hy ↦ ⟨_, units_map_mem_ideleCMSubtorus_iff.1 (by rwa [hy']), hy'⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact units_map_mem_ideleCMSubtorus_iff.2 hx

end TauCeti.GlobalNumberFields
