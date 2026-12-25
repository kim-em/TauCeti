/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Hanf.Defs
public import TauCeti.ModelTheory.Infinitary.LanguageMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Hanf numbers along injective language maps

Along an injective language map {forward_lean}`(g : L →ᴸ L')`, a sentence $`\varphi` and its image
{name (full := FirstOrder.Language.LHom.onBoundedFormulaInf)}`LHom.onBoundedFormulaInf` of g applied
to φ have nonempty models of the same sizes. A nonempty model of $`\varphi` expands to a model of
the image on the same carrier
({name (full := FirstOrder.Language.LHom.defaultExpansion)}`LHom.defaultExpansion`), interpreting
the symbols outside the range of $`g` arbitrarily, and a model of the image restricts to a model of
$`\varphi` on the same carrier ({name (full := FirstOrder.Language.LHom.reduct)}`LHom.reduct`). So
$`\varphi` and its image have the same Hanf bounds and Hanf number, by
{name (full := FirstOrder.Language.hanfNumber_congr_of_spectrum)}`hanfNumber_congr_of_spectrum`.

Injectivity is needed for the expansion. A map identifying two constants $`c` and $`d` sends the
sentence "$`c \ne d` and there are exactly two elements", of Hanf number $`3`, to a sentence with no
model, of Hanf number $`0`.

## Main results

* {forward}`FirstOrder.Language.LHom.spectrum_iff_onBoundedFormulaInf`: along an injective language
  map, a sentence and its image have nonempty models of the same sizes.
* {forward}`FirstOrder.Language.LHom.hasArbLargeModels_onBoundedFormulaInf`,
  {forward}`FirstOrder.Language.LHom.isHanfBound_onBoundedFormulaInf` and
  {forward}`FirstOrder.Language.LHom.hanfNumber_onBoundedFormulaInf`: the image of a sentence along
  an injective language map has the same Hanf notions.
-/

public section

universe u v u' v' w

namespace FirstOrder.Language.LHom

open Cardinal

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {g : L →ᴸ L'} (hg : g.Injective)
  (φ : L.Sentenceω)
include hg

/-- Along an injective language map, a sentence and its image have nonempty models of the same
sizes: expansion and restriction keep the carrier. -/
theorem spectrum_iff_onBoundedFormulaInf (κ : Cardinal.{w}) :
    (∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) ↔
      ∃ (N : Type w) (_ : L'.Structure N), Nonempty N ∧
        SentenceInf.Realize (g.onBoundedFormulaInf φ) N ∧ κ ≤ #N := by
  classical
  refine ⟨fun ⟨M, _, ⟨m⟩, hφ, hκ⟩ => ?_, fun ⟨N, _, hN, hψ, hκ⟩ => ?_⟩
  · -- expand along `g`, interpreting the symbols outside its range arbitrarily
    let _ : Inhabited M := ⟨m⟩
    let _ : L'.Structure M := g.defaultExpansion M
    have : g.IsExpansionOn M := hg.isExpansionOn_default M
    exact ⟨M, inferInstance, ⟨m⟩, (g.realize_sentenceInf_onBoundedFormulaInf φ).2 hφ, hκ⟩
  · -- restrict along `g`
    let _ : L.Structure N := g.reduct N
    exact ⟨N, inferInstance, hN, (g.realize_sentenceInf_onBoundedFormulaInf φ).1 hψ, hκ⟩

/-- Along an injective language map, a sentence has arbitrarily large models exactly when its image
does. -/
theorem hasArbLargeModels_onBoundedFormulaInf :
    HasArbLargeModels.{u', v', w} (g.onBoundedFormulaInf φ) ↔ HasArbLargeModels.{u, v, w} φ :=
  (hasArbLargeModels_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

/-- Along an injective language map, a sentence and its image have the same Hanf bounds. -/
theorem isHanfBound_onBoundedFormulaInf {κ : Cardinal.{w}} :
    IsHanfBound (g.onBoundedFormulaInf φ) κ ↔ IsHanfBound φ κ :=
  (isHanfBound_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

/-- Along an injective language map, a sentence and its image have the same Hanf number. -/
theorem hanfNumber_onBoundedFormulaInf :
    hanfNumber.{u', v', w} (g.onBoundedFormulaInf φ) = hanfNumber.{u, v, w} φ :=
  (hanfNumber_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

end FirstOrder.Language.LHom
