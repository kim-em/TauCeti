/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Relabelling the coordinates of maps between framed spaces

Let $`E` be a CM field, $`s` signs on $`n` and $`s'` signs on $`n'`. Relabelling the coordinates
along bijections $`e : n \simeq n_1` and $`e' : n' \simeq n_2`
({name}`TauCeti.adelicUnitaryGroup.reindexEquiv`) keeps the determinant, and relabels the action
$`x \mapsto h x g^{-1}` of $`G(s) \times G(s')` on the maps
({name}`TauCeti.adelicUnitaryGroup.onHom`) along $`e' \times e`. The second statement is written
with an extra block over the empty coordinates, the form in which products of spaces of data take
it.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.det_reindexEquiv`: relabelling keeps the determinant.
* {forward}`TauCeti.adelicUnitaryGroup.coe_onHom_reindexEquiv`: $`x \mapsto h_1 x g_1^{-1}` for the
  relabelled points is the relabelling of $`\operatorname{diag}(x \mapsto h x g^{-1}, 1)` along
  $`(n' \times n) \oplus \emptyset \simeq n_2 \times n_1`.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- Relabelling the coordinates keeps the determinant. -/
@[simp]
theorem det_reindexEquiv (e : n ≃ n₁) (g : adelicUnitaryGroup E s) :
    det E (s ∘ e.symm) (reindexEquiv E e s g) = det E s g := by
  refine Subtype.ext ?_
  simp only [coe_det, coe_reindexEquiv, Equiv.det_reindexGL]

/-- $`x \mapsto h_1 x g_1^{-1}` for the relabelled points
$`g_1 = \operatorname{reindexEquiv}(e, g)`, $`h_1 = \operatorname{reindexEquiv}(e', h)` is the
relabelling of $`\operatorname{diag}(x \mapsto h x g^{-1}, 1)` along
$`(n' \times n) \oplus \emptyset \simeq n_2 \times n_1`.
-/
theorem coe_onHom_reindexEquiv (e : n ≃ n₁) (e' : n' ≃ n₂) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    (onHom E (s ∘ e.symm) (s' ∘ e'.symm) (reindexEquiv E e s g, reindexEquiv E e' s' h) :
        GL (n₂ × n₁) (InfiniteAdeleRing E) × GL (n₂ × n₁) 𝔸ᶠ[E]) =
      reindexEquiv E ((Equiv.sumEmpty _ _).trans (e'.prodCongr e)) (Sum.elim (pairSigns s' s) 1)
        (sumHom E (pairSigns s' s) (1 : Empty → ℤˣ) (onHom E s s' (g, h), 1)) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) (Units.ext (Matrix.ext fun i j ↦ ?_)) <;>
  -- Entrywise bookkeeping: both sides are the entry `(h x g⁻¹)` at the relabelled indices.
  simp only [coe_onHom, coe_reindexEquiv, GeneralLinearGroup.coe_kroneckerHom,
    Equiv.coe_reindexGL, GeneralLinearGroup.coe_inverseTranspose, ← map_inv, coe_units_inv,
    transpose_submatrix, kroneckerMap_apply, submatrix_apply, transpose_apply, coe_sumHom,
    OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, coe_fromBlocksGL, Units.val_one,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.sumEmpty_symm_apply, fromBlocks_apply₁₁]

end TauCeti.adelicUnitaryGroup
