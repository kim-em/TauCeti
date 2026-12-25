/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Signs of a framed hermitian space with an isotropic frame

Let $`E` be a CM field and $`V = (J, x)` a hermitian space with an adelic frame of signs $`s`
({name}`TauCeti.FramedHermitianSpace`). If a left-invertible $`k \in M_{n\times p}(E)` is isotropic,
$`k^* J k = 0`, then each sign $`\pm1` occurs at least $`p` times in $`s`
({forward}`TauCeti.FramedHermitianSpace.card_le_card_preimage_of_isotropic`).

At any infinite place $`w`, the frame $`x_w` carries $`J` to $`\operatorname{diag}(s)`
({name}`TauCeti.FramedHermitianSpace.map_star_mul_gram_mul_fst`), so $`x_w^{-1} k` is a
left-invertible complex matrix isotropic for $`\operatorname{diag}(s)`, and
{name}`TauCeti.card_le_card_preimage_of_leftInv_of_isotropic` applies.

This is the sign count in the splitting of a space along an isotropic frame, and follows the
source's sign-count lemma for isotropic frames in the source's Witt-theory file on the Iwasawa
decomposition of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder

namespace TauCeti.FramedHermitianSpace

variable {E ι p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype p] [DecidableEq p]

open scoped Classical in
/-- *Sign count of an isotropic frame.* If $`k \in M_{n\times p}(E)` is left invertible and
isotropic for the Gram matrix of a space with an adelic frame of signs {lean}`s`, then each sign
{lean}`ε` occurs at least {lean}`p` times in {lean}`s`. -/
theorem card_le_card_preimage_of_isotropic {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {k : Matrix ι p E} (hk : ∃ L : Matrix p ι E, L * k = 1) (hiso : kᴴ * V.gram * k = 0)
    (ε : ℤˣ) : Fintype.card p ≤ Fintype.card (s ⁻¹' {ε}) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  -- The frame read in `ℂ` at `w`.
  let g : GL ι ℂ := GeneralLinearGroup.map (infiniteAdeleToComplex E w) V.frame.1
  have hfr : star (g : Matrix ι ι ℂ) * V.gram.map w.embedding * g =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
    simpa only [g, GeneralLinearGroup.map, RingHom.toMonoidHom_eq_coe, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using V.map_star_mul_gram_mul_fst w
  refine card_le_card_preimage_of_leftInv_of_isotropic
    (X := (g : Matrix ι ι ℂ)⁻¹ * k.map w.embedding) ?_ ?_ ε
  · rw [← coe_units_inv]
    exact mem_unimodularFrames_iff.mp (mul_mem_unimodularFrames g⁻¹
      (w.embedding.map_mem_unimodularFrames (mem_unimodularFrames_iff.mpr hk)))
  · -- The frame equation at `w` turns the `diag(s)`-pairing into the `J_w`-pairing.
    rw [conjTranspose_inv_mul_mul_mul_inv_mul hfr,
      conjTranspose_map_mul_mul (NumberField.IsCMField.complexEmbedding_complexConj E w.embedding),
      hiso, Matrix.map_zero _ (map_zero _)]

end TauCeti.FramedHermitianSpace
