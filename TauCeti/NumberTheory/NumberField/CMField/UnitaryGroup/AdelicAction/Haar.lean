/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic unitary group preserves Haar measure

The adelic unitary group $`G(s) = G_{\infty}(s) \times G_f` acts on the adelic vectors
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` componentwise by matrices,
and preserves every additive Haar measure on them. An invertible matrix $`g` over $`E_{\infty}` or
over $`\mathbb{A}_f` scales Haar measure on column vectors by the Haar character of its determinant
$`d`. For $`g` in $`G_{\infty}(s)` or $`G_f`, $`d` is a unitary scalar,
{forward_lean}`star d * d = 1`, and conjugation is a continuous ring involution, so $`d` has
character one ({name}`MeasureTheory.distribHaarChar_eq_one_of_mem_unitary`). On the product, the
Haar character is the product of the characters of the two components.

In particular $`G(s)` preserves the measure {name}`TauCeti.WeilData.vacuumMeasure` of the adelic
vacuum, an additive Haar measure ({name}`TauCeti.WeilData.isAddHaarMeasure_vacuumMeasure`): this is
the invariance of the measure required of a Weil multiplier of $`G(s)`
({name}`TauCeti.HeisenbergDatum.Multiplier.measurePreserving_smul`). Together with the invariance of
the adelic Heisenberg datum $`\beta_s` of $`t = j/2`
({name}`TauCeti.adelicHeisenbergDatum_smul_smul`) and the properties of the adelic multiplier
$`\Delta` ({name}`TauCeti.WeilData.weilMultiplier`), it makes $`(G(s), \Delta)` a multiplier for
$`(\beta_s, \mu)` ({forward}`TauCeti.WeilData.adelicMultiplier`).

## Main results

* {forward}`TauCeti.infiniteAdelicUnitaryGroup.distribHaarChar_eq_one`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.distribHaarChar_eq_one`: every element of
  $`G_{\infty}(s)`, resp. $`G_f`, has Haar character $`1` on $`E_{\infty}^{\iota}`, resp.
  $`\mathbb{A}_f^{\iota}`.
* {forward}`TauCeti.infiniteAdelicUnitaryGroup.measurePreserving_smul`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.measurePreserving_smul`: hence it preserves every
  additive Haar measure there.
* {forward}`TauCeti.adelicUnitaryGroup.distribHaarChar_eq_one`,
  {forward}`TauCeti.adelicUnitaryGroup.measurePreserving_smul`: every $`g \in G(s)` has Haar
  character $`1` on $`\mathbb{A}^{\iota}`, and preserves every additive Haar measure on
  $`\mathbb{A}^{\iota}`.

## Main definitions

* {forward}`TauCeti.WeilData.adelicMultiplier`: the adelic multiplier $`\Delta` of $`G(s)`, as a
  multiplier for the adelic Heisenberg datum $`\beta_s` and the measure $`\mu` of the adelic vacuum.

## Attribution

The invariance of the measure of the adelic vacuum under $`G(s)` is part of the action
[New.adelicAction][AdelicRepresentation-190] in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at [72fead1][grhlean-72fead1] (Apache 2.0,
Copyright 2026 Anthropic, PBC). The statements and proofs here, through Haar characters, are written
independently.

[AdelicRepresentation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean
[AdelicRepresentation-190]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean#L190
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

/-- *An archimedean adelic unitary matrix has Haar character one* on $`E_{\infty}^{\iota}`: the Haar
character of an invertible matrix over $`E_{\infty}` is that of its determinant, a unitary scalar.
-/
@[simp high]
theorem distribHaarChar_eq_one (g : infiniteAdelicUnitaryGroup E s) :
    distribHaarChar (ι → InfiniteAdeleRing E) (g : GL ι (InfiniteAdeleRing E)) = 1 := by
  rw [GeneralLinearGroup.distribHaarChar_pi_infiniteAdeleRing,
    ← GlobalNumberFields.distribHaarChar_infiniteAdeleRing]
  refine distribHaarChar_eq_one_of_mem_unitary ?_
  rw [GeneralLinearGroup.val_det_apply]
  exact det_mem_unitary_of_mem_unitaryGroupOf (isUnit_diagonal_intCast_units s) g.property

/-- *The archimedean adelic unitary group preserves Haar measure* on $`E_{\infty}^{\iota}`: every
$`g \in G_{\infty}(s)` preserves every additive Haar measure {lean}`μ` on $`E_{\infty}^{\iota}`. -/
theorem measurePreserving_smul (g : infiniteAdelicUnitaryGroup E s)
    (μ : Measure (ι → InfiniteAdeleRing E)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (g • · : (ι → InfiniteAdeleRing E) → ι → InfiniteAdeleRing E) μ μ := by
  -- `g` acts through its image in `GL`.
  simpa only [Subgroup.smul_def] using
    μ.measurePreserving_smul_of_distribHaarChar_eq_one (g := (g : GL ι (InfiniteAdeleRing E)))
      (distribHaarChar_eq_one g)

end infiniteAdelicUnitaryGroup

namespace finiteAdelicUnitaryGroup

/-- *A finite adelic unitary matrix has Haar character one* on $`\mathbb{A}_f^{\iota}`: the Haar
character of an invertible matrix over $`\mathbb{A}_f` is that of its determinant, a unitary scalar.
-/
@[simp high]
theorem distribHaarChar_eq_one (g : finiteAdelicUnitaryGroup E ι) :
    distribHaarChar (ι → 𝔸ᶠ[E]) (g : GL ι 𝔸ᶠ[E]) = 1 := by
  rw [GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det]
  refine distribHaarChar_eq_one_of_mem_unitary ?_
  rw [GeneralLinearGroup.val_det_apply]
  exact det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property)

/-- *The finite adelic unitary group preserves Haar measure* on $`\mathbb{A}_f^{\iota}`: every
$`g \in G_f` preserves every additive Haar measure {lean}`μ` on $`\mathbb{A}_f^{\iota}`. -/
theorem measurePreserving_smul (g : finiteAdelicUnitaryGroup E ι)
    (μ : Measure (ι → 𝔸ᶠ[E])) [μ.IsAddHaarMeasure] :
    MeasurePreserving (g • · : (ι → 𝔸ᶠ[E]) → ι → 𝔸ᶠ[E]) μ μ := by
  -- `g` acts through its image in `GL`.
  simpa only [Subgroup.smul_def] using
    μ.measurePreserving_smul_of_distribHaarChar_eq_one (g := (g : GL ι 𝔸ᶠ[E]))
      (distribHaarChar_eq_one g)

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

/-- Each $`g \in G(s)` acts continuously on
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`, componentwise. Stated
directly, since searching for it through the subgroup instances is slow. -/
local instance instContinuousConstSMulProd :
    ContinuousConstSMul (adelicUnitaryGroup E s) ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :=
  have : ContinuousConstSMul (adelicUnitaryGroup E s) (ι → InfiniteAdeleRing E) :=
    ContinuousSMul.continuousConstSMul
  have : ContinuousConstSMul (adelicUnitaryGroup E s) (ι → 𝔸ᶠ[E]) :=
    ContinuousSMul.continuousConstSMul
  Prod.continuousConstSMul

/-- *The adelic unitary group has Haar character one* on
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`: the character of the
componentwise action is the product of the characters of $`g_{\infty}` on $`E_{\infty}^{\iota}` and
of $`g_f` on $`\mathbb{A}_f^{\iota}`. -/
@[simp high]
theorem distribHaarChar_eq_one (g : adelicUnitaryGroup E s) :
    distribHaarChar ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) g = 1 := by
  -- On each factor `G(s)` acts through its projection to that component
  -- (`instDistribMulActionInfinite`, `instDistribMulActionFinite`), so `g` has the character of
  -- `g_∞`, resp. `g_f`, there (`distribHaarChar_compHom`).
  have h_inf : distribHaarChar (ι → InfiniteAdeleRing E) g = distribHaarChar
      (ι → InfiniteAdeleRing E) (infinitePart E s g : GL ι (InfiniteAdeleRing E)) := by
    rw [coe_infinitePart]
    exact distribHaarChar_compHom ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype) g
  have h_fin : distribHaarChar (ι → 𝔸ᶠ[E]) g =
      distribHaarChar (ι → 𝔸ᶠ[E]) (finitePart E s g : GL ι 𝔸ᶠ[E]) := by
    rw [coe_finitePart]
    exact distribHaarChar_compHom ((MonoidHom.snd _ _).comp (adelicUnitaryGroup E s).subtype) g
  rw [distribHaarChar_prod, h_inf, h_fin, infiniteAdelicUnitaryGroup.distribHaarChar_eq_one,
    finiteAdelicUnitaryGroup.distribHaarChar_eq_one, mul_one]

/-- *The adelic unitary group preserves Haar measure* on the adelic vectors: every $`g \in G(s)`
preserves every additive Haar measure {lean}`μ` on
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`, for instance the measure
{name}`TauCeti.WeilData.vacuumMeasure` of the adelic vacuum. -/
theorem measurePreserving_smul (g : adelicUnitaryGroup E s)
    (μ : Measure ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) [μ.IsAddHaarMeasure] :
    MeasurePreserving (g • · : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) → _) μ μ :=
  μ.measurePreserving_smul_of_distribHaarChar_eq_one (distribHaarChar_eq_one g)

end adelicUnitaryGroup

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ)

variable (s) in
/-- The *adelic multiplier of $`G(s)`* for the adelic Heisenberg datum $`\beta_s` of $`t = j/2` and
the measure $`\mu` of the adelic vacuum: $`g \mapsto \Delta(g)`
({name}`TauCeti.WeilData.weilMultiplier`), where $`G(s)` acts on $`\mathbb{A}^{\iota}` by matrices,
preserving $`\beta_s` and $`\mu`. -/
noncomputable def adelicMultiplier :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).Multiplier
      (W.vacuumMeasure ι) (adelicUnitaryGroup E s) where
  toFun := W.weilMultiplier
  apply_smul_smul := adelicHeisenbergDatum_smul_smul _ _
  measurePreserving_smul g := adelicUnitaryGroup.measurePreserving_smul g _
  continuous_toFun := W.continuous_weilMultiplier
  map_one' := W.weilMultiplier_one
  map_inv' := W.weilMultiplier_inv

/-- The multiplier of $`g \in G(s)` is $`\Delta(g)`. -/
@[simp]
theorem adelicMultiplier_apply (g : adelicUnitaryGroup E s) :
    W.adelicMultiplier s g = W.weilMultiplier g := (rfl)

end WeilData

end TauCeti
