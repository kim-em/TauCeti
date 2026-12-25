/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.CMType.RelativeNorm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of splitting characters

Let $`L / E` be an extension of fields with a CM type $`\Phi` on $`E`, and let $`\Psi` be the CM
type of $`L` induced by $`\Phi`: the embeddings of $`L` whose restriction to $`E` lies in $`\Phi`. A
splitting character $`\upsilon` of $`E` for $`\Phi` composed with the norm map of idele classes
$`N_{L/E} : C_L \to C_E` is the base change $`\upsilon \circ N_{L/E}`, and this file compares it
with a splitting character of $`L` for $`\Psi`.

The comparison happens at the infinite places. Every place $`w` of $`L` above a place $`v` of $`E`
is complex over complex, so $`L_w = E_v` and the local norm $`N_{L_w/E_v}` is the inverse of the
completion map. Read in the CM coordinates $`\Phi_v : E_v \to \mathbb{C}` and
$`\Psi_w : L_w \to \mathbb{C}` it is the identity
({name}`TauCeti.CMType.completionEmbedding_norm_induced`), because $`\Psi_w` restricted to $`E` is
$`\Phi_v`. Grouping the places of $`L` by the place of $`E` below them, the phase
$`\prod_v \Phi_v(x_v) / |x_v|` of $`N_{L/E}(x)` is the phase $`\prod_w \Psi_w(x_w) / |x_w|` of $`x`
({forward}`TauCeti.CMType.idelePhase_ideleNormMap`). The norm of an idele whose finite part is a
unit of $`\hat{O}_L` has finite part a unit of $`\hat{O}_E`, so $`\upsilon \circ N_{L/E}` agrees
with the phase for $`\Psi` at such ideles. When $`L` is a CM field, the norm of idele classes
commutes with complex conjugation
({name}`TauCeti.GlobalNumberFields.ideleClassNormMap_complexConj_smul`), so conjugation inverts
$`\upsilon \circ N_{L/E}` and the base change is a splitting character of $`L` for $`\Psi`.

## Main results

* {forward}`TauCeti.CMType.idelePhase_ideleNormMap`: the phase of $`N_{L/E}(x)` for $`\Phi` is the
  phase of $`x` for the induced CM type.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.baseChange_apply_of_mem_integralUnits`:
  the base change of a splitting character is the induced phase on the ideles with finite part in
  $`\hat{O}_L^\times`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.baseChange`: for a CM field
  $`L \supseteq E`, the base change of a splitting character for $`\Phi` is a splitting character
  for the induced CM type.

## Attribution

The statement follows the source's theorem on the existence of splitting characters for CM types
over a subfield in [grh/src/Lib/ClassField/Grunwald.lean][Grunwald] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), where the splitting character of the larger field is the composite with the
norm.

[Grunwald]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open scoped NumberField AdeleGaloisAction
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.CMType

variable {E L : Type*} [Field E] [Field L] [Algebra E L] (Φ : CMType E)

variable [NumberField E] [NumberField L]

open TauCeti.GlobalNumberFields

/-- The phase factor of $`N_{L/E}(x)` at an infinite place {lean}`v` of {lean}`E` is the product of
the phase factors of {lean}`x` for the induced CM type at the places above {lean}`v`. -/
private theorem phase_ideleInfiniteCoord_ideleNormMap (v : InfinitePlace E)
    [Fintype {w : InfinitePlace L // w.LiesOver v}] (x : IdeleGroup (𝓞 L) L) :
    Φ.completionEmbedding v (v.ideleInfiniteCoord (ideleNormMap E L x)) /
        ‖(v.ideleInfiniteCoord (ideleNormMap E L x) : v.Completion)‖ =
      ∏ w : {w : InfinitePlace L // w.LiesOver v},
        (Φ.induced (algebraMap E L)).completionEmbedding w.val (w.val.ideleInfiniteCoord x) /
          ‖(w.val.ideleInfiniteCoord x : w.val.Completion)‖ := by
  rw [ideleInfiniteCoord_ideleNormMap, finprod_eq_prod_of_fintype, Units.coe_prod, map_prod,
    norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have := w.property
  rw [Algebra.coe_normUnits, ← Φ.norm_completionEmbedding v, completionEmbedding_norm_induced,
    norm_completionEmbedding]

/-- *The phase of a norm.* The phase $`\prod_v \Phi_v(y_v) / |y_v|` of the norm $`y = N_{L/E}(x)` is
the phase $`\prod_w \Psi_w(x_w) / |x_w|` of {lean}`x` for the CM type $`\Psi` of {lean}`L` induced
by {lean}`Φ`. -/
@[simp]
theorem idelePhase_ideleNormMap (x : IdeleGroup (𝓞 L) L) :
    Φ.idelePhase (ideleNormMap E L x) = (Φ.induced (algebraMap E L)).idelePhase x := by
  ext
  rw [coe_idelePhase_apply, coe_idelePhase_apply,
    prod_eq_prod_finprod_liesOver (K := L) E]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let _ : Fintype {w : InfinitePlace L // w.LiesOver v} := Fintype.ofFinite _
  rw [phase_ideleInfiniteCoord_ideleNormMap, finprod_eq_prod_of_fintype]

end TauCeti.CMType

namespace TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

variable {E L : Type*} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [Algebra E L] {Φ : CMType E} {υ : HeckeCharacter E}

/-- *The base change of a splitting character on the integral ideles.* At an idele {lean}`x` of
{lean}`L` whose finite part is a unit of $`\hat{O}_L`, $`\upsilon(N_{L/E}(x))` is the phase
$`\prod_w \Psi_w(x_w) / |x_w|` of {lean}`x` for the CM type $`\Psi` of {lean}`L` induced by
{lean}`Φ`. -/
theorem baseChange_apply_of_mem_integralUnits (hυ : υ.IsSplitting Φ) (x : IdeleGroup (𝓞 L) L)
    (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x ∈ FiniteAdeleRing.integralUnits (𝓞 L) L) :
    (baseChange L υ x : ℂ) = (Φ.induced (algebraMap E L)).idelePhase x := by
  rw [baseChange_apply, ideleClassNormMap_mk,
    hυ.apply_of_mem_integralUnits _ (toFiniteIdele_ideleNormMap_mem_integralUnits hx),
    CMType.idelePhase_ideleNormMap]

/-- *Base change of splitting characters along a CM extension.* For a splitting character {lean}`υ`
of {lean}`E` for {lean}`Φ` and a CM field $`L \supseteq E`, the composite $`\upsilon \circ N_{L/E}`
is a splitting character of {lean}`L` for the CM type induced by {lean}`Φ`. -/
theorem baseChange [IsCMField L] (hυ : υ.IsSplitting Φ) :
    (baseChange L υ).IsSplitting (Φ.induced (algebraMap E L)) where
  norm_apply c := by rw [baseChange_apply]; exact hυ.norm_apply _
  apply_conj c := by
    rw [baseChange_apply, baseChange_apply, ideleClassNormMap_complexConj_smul, hυ.apply_conj]
  apply_of_mem_integralUnits := hυ.baseChange_apply_of_mem_integralUnits

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting
