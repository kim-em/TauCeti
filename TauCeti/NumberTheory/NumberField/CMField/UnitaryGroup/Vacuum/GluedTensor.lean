/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Pairs
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubleLiftGluing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Translations
import scripts.DocRoles

set_option doc.verso true

/-!
# Plain and glued tensors of a chain of double lifts

Let $`W` be Weil data for a CM field $`E`, let $`X \colon \mathbb{N} \to \operatorname{Type}` be a
chain of finite index types $`X_0, X_1, \ldots`, and let $`s_j` be signatures of
$`\operatorname{Hom}(X_j, X_{j+1})`. Grouping the chain into $`p` double lifts
$`X_{2i} \to X_{2i+1} \to X_{2i+2}`, the tensor space of data for the chain is
$`\bigotimes_{i : \operatorname{Fin}(p)} \left(\mathcal{S}(\operatorname{Hom}(X_{2i}, X_{2i+1})) \otimes \mathcal{S}(\operatorname{Hom}(X_{2i+1}, X_{2i+2}))\right)`
({forward}`TauCeti.WeilData.ChainTensor`), the {name}`PiTensorProduct` of pairs of full data spaces.

For a translation $`x` ({name}`TauCeti.WeilData.ChainTranslation`) with translates
$`v_j(x) = \varrho_f(x_j) \operatorname{vac}^\circ` ({name}`TauCeti.WeilData.chainTranslate`), the
_plain vacuum_ of $`x` is the pure tensor $`\bigotimes_i (v_{2i}(x) \otimes v_{2i+1}(x))`
({forward}`TauCeti.WeilData.plainVacuum`); flattening the pairs along
{name}`TauCeti.PiTensorProduct.ofPairsMap` gives $`\bigotimes_{k : \operatorname{Fin}(2 p)} v_k(x)`.
The *chain gluing operator* ({forward}`TauCeti.WeilData.chainGluing`) is
$`\bigotimes_i \operatorname{Glue}_i`, where $`\operatorname{Glue}_i` is the double-lift gluing
{name}`TauCeti.WeilData.doubleLiftGluing` of the $`i`-th double lift with distinguished basis
vectors $`\operatorname{last}(i)` and $`\operatorname{last}(i + 1)`. The _glued vacuum_ of $`x` is
$`\bigotimes_i \operatorname{Glue}_i(v_{2i}(x) \otimes v_{2i+1}(x))`
({forward}`TauCeti.WeilData.gluedVacuum`), the image of the plain vacuum under the chain gluing
operator. For a finitely supported coefficient function $`\Psi` on translations, the _plain tensor_
and the _glued tensor_ are $`\sum_x \Psi(x) \cdot \operatorname{plainVacuum}(x)` and
$`\sum_x \Psi(x) \cdot \operatorname{gluedVacuum}(x)` ({forward}`TauCeti.WeilData.plainTensor`,
{forward}`TauCeti.WeilData.gluedTensor`).

## Main definitions

* {forward}`TauCeti.WeilData.ChainTensor`: the tensor space of data for $`p` double lifts.
* {forward}`TauCeti.WeilData.plainVacuum`, {forward}`TauCeti.WeilData.plainTensor`: the unglued
  vacuum and plain tensor of a finitely supported coefficient function on translations.
* {forward}`TauCeti.WeilData.chainGluing`, {forward}`TauCeti.WeilData.gluedVacuum`,
  {forward}`TauCeti.WeilData.gluedTensor`: the chain gluing operator, the glued vacuum of a
  translation, and the glued tensor.

## Main results

* {forward}`TauCeti.WeilData.ofPairsMap_plainVacuum`,
  {forward}`TauCeti.WeilData.ofPairsMap_plainTensor`: flattening the paired plain vacuum and plain
  tensor recovers $`\bigotimes_k v_k(x)` and its sum.
* {forward}`TauCeti.WeilData.gluedVacuum_eq_chainGluing_plainVacuum`,
  {forward}`TauCeti.WeilData.gluedTensor_eq_chainGluing_comp_plainTensor`: the glued vacuum and
  glued tensor are the images of the plain vacuum and plain tensor under
  {forward (full := TauCeti.WeilData.chainGluing)}`chainGluing`.
* {forward}`TauCeti.WeilData.gluedVacuum_eq_sum`: expanding the glued vacuum over tuples of residue
  classes.

## Provenance

Adapted from New.Data.ChainTensor, New.Data.gluedDoubleLiftDatum, New.Data.gluedVacuum,
New.Data.plainTensor and New.Data.gluedTensor in
[src/New/UpperBound/Objects/Columns.lean][Columns] (and New.Data.ungluedVacuum in
[src/New/UpperBound/Divisibility/ChainDatumExpansion.lean][ChainDatumExpansion]) of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). There the chain and the scale are fields of a fixed datum, and tensors are built on a custom
TensorChain of finite parts; here they are parameters, and the tensor space is Mathlib's
{name}`PiTensorProduct` of pairs of full data spaces.

[Columns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Columns.lean
[ChainDatumExpansion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainDatumExpansion.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

namespace WeilData

variable {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- The tensor space
$`\bigotimes_{i : \operatorname{Fin}(p)} \left(\mathcal{S}(\operatorname{Hom}(X_{2i}, X_{2i+1})) \otimes \mathcal{S}(\operatorname{Hom}(X_{2i+1}, X_{2i+2}))\right)`
of data for a chain of {lean}`p` double lifts $`X_0 \to X_1 \to \cdots \to X_{2p}` with signatures
{lean}`s`. -/
abbrev ChainTensor (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) : Type _ :=
  ⨂[ℂ] i : Fin p, (W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))

/-- The *plain vacuum* (unglued tensor) of a translation {lean}`x` for {lean}`p` double lifts:
$`\bigotimes_{i : \operatorname{Fin}(p)} (v_{2i}(x) \otimes v_{2i+1}(x))`. -/
noncomputable def plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) : W.ChainTensor s p :=
  PiTensorProduct.tprod ℂ fun i : Fin p ↦
    W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1)

/-- The plain vacuum of {lean}`x` is the pure tensor of $`v_{2i}(x) \otimes v_{2i+1}(x)`. -/
theorem plainVacuum_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) :
    W.plainVacuum c s p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1) :=
  (rfl)

/-- The plain vacuum of a translation whose first $`2 \cdot p` matrices are integral is the tensor
of the integral vacua. -/
theorem plainVacuum_of_mem_piIntegralAdeles (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {x : ChainTranslation E X}
    (hx : ∀ j < 2 * p, x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)) :
    W.plainVacuum c s p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.integralVacuum c (s (2 * i)) ⊗ₜ[ℂ] W.integralVacuum c (s (2 * i + 1)) := by
  rw [plainVacuum_def]
  congr 1
  ext i
  rw [W.chainTranslate_of_mem_piIntegralAdeles c s (hx (2 * i) (by omega)),
    W.chainTranslate_of_mem_piIntegralAdeles c s (hx (2 * i + 1) (by omega))]

/-- The plain vacuum of the zero translation is the tensor of the integral vacua. -/
@[simp]
theorem plainVacuum_zero (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) :
    W.plainVacuum c s p 0 =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.integralVacuum c (s (2 * i)) ⊗ₜ[ℂ] W.integralVacuum c (s (2 * i + 1)) :=
  W.plainVacuum_of_mem_piIntegralAdeles c s p fun _ _ ↦ zero_mem _

/-- Flattening the paired plain vacuum along {name}`TauCeti.PiTensorProduct.ofPairsMap` recovers
$`\bigotimes_{k : \operatorname{Fin}(2 p)} v_k(x)`. -/
@[simp]
theorem ofPairsMap_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) :
    TauCeti.PiTensorProduct.ofPairsMap ℂ (fun j ↦ W.spaceOfData (s j)) p
        (W.plainVacuum c s p x) =
      PiTensorProduct.tprod ℂ fun k : Fin (2 * p) ↦ W.chainTranslate c s x k :=
  TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul (fun j ↦ W.chainTranslate c s x j) p

/-- The *plain tensor* of a finitely supported coefficient function $`\Psi` on translations:
$`\sum_x \Psi(x) \cdot \bigotimes_i (v_{2i}(x) \otimes v_{2i+1}(x))`. -/
noncomputable def plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) :
    (ChainTranslation E X →₀ ℂ) →ₗ[ℂ] W.ChainTensor s p :=
  Finsupp.linearCombination ℂ (W.plainVacuum c s p)

/-- The plain tensor of {lean}`Ψ` is $`\sum_x \Psi(x) \cdot \operatorname{plainVacuum}(x)`. -/
theorem plainTensor_apply (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (Ψ : ChainTranslation E X →₀ ℂ) :
    W.plainTensor c s p Ψ = Ψ.sum fun x a ↦ a • W.plainVacuum c s p x :=
  Finsupp.linearCombination_apply _ _

/-- The plain tensor of a single coefficient {lean}`a` at {lean}`x` is
$`a \cdot \operatorname{plainVacuum}(x)`. -/
@[simp]
theorem plainTensor_single (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) (a : ℂ) :
    W.plainTensor c s p (Finsupp.single x a) = a • W.plainVacuum c s p x :=
  Finsupp.linearCombination_single _ _ _

/-- Flattening the plain tensor of {lean}`Ψ` along {name}`TauCeti.PiTensorProduct.ofPairsMap` gives
$`\sum_x \Psi(x) \cdot \bigotimes_{k : \operatorname{Fin}(2 p)} v_k(x)`. -/
theorem ofPairsMap_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (Ψ : ChainTranslation E X →₀ ℂ) :
    TauCeti.PiTensorProduct.ofPairsMap ℂ (fun j ↦ W.spaceOfData (s j)) p
        (W.plainTensor c s p Ψ) =
      Ψ.sum fun x a ↦
        a • PiTensorProduct.tprod ℂ fun k : Fin (2 * p) ↦ W.chainTranslate c s x k := by
  rw [plainTensor_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, ofPairsMap_plainVacuum]

variable (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) [NeZero N]

/-- The *gluing operator* on a chain of {lean}`p` double lifts $`X_0 \to X_1 \to \cdots \to X_{2p}`:
$`\bigotimes_{i : \operatorname{Fin}(p)} \operatorname{Glue}_i`, where $`\operatorname{Glue}_i` is
{name}`doubleLiftGluing` for the $`i`-th double lift $`X_{2i} \to X_{2i+1} \to X_{2i+2}` with
distinguished basis vectors $`\operatorname{last}(i)` and $`\operatorname{last}(i + 1)`. -/
noncomputable def chainGluing (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ) :
    Module.End ℂ (W.ChainTensor s p) :=
  PiTensorProduct.map fun i : Fin p ↦
    W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))

/-- The chain gluing operator is the tensor product of the double-lift gluings
$`\operatorname{Glue}_i`. -/
theorem chainGluing_def (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ) :
    W.chainGluing P N s last p =
      PiTensorProduct.map fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1)) :=
  (rfl)

/-- Applying {name}`chainGluing` to a pure tensor applies {name}`doubleLiftGluing` to each double
lift. -/
@[simp]
theorem chainGluing_tprod (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ)
    (f : ∀ i : Fin p, W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1))) :
    W.chainGluing P N s last p (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1)) (f i) :=
  PiTensorProduct.map_tprod _ f

/-- The *glued vacuum* of a translation {lean}`x` for {lean}`p` double lifts:
$`\bigotimes_{i : \operatorname{Fin}(p)} \operatorname{Glue}_i(v_{2i}(x) \otimes v_{2i+1}(x))`. -/
noncomputable def gluedVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) : W.ChainTensor s p :=
  PiTensorProduct.tprod ℂ fun i : Fin p ↦
    W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
      (W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1))

/-- The glued vacuum of {lean}`x` is
$`\bigotimes_{i : \operatorname{Fin}(p)} \operatorname{Glue}_i(v_{2i}(x) \otimes v_{2i+1}(x))`. -/
theorem gluedVacuum_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
          (W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1)) :=
  (rfl)

/-- The glued vacuum of {lean}`x` is the image of the plain vacuum of {lean}`x` under
{name}`chainGluing`. -/
theorem gluedVacuum_eq_chainGluing_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x = W.chainGluing P N s last p (W.plainVacuum c s p x) :=
  (W.chainGluing_tprod P N s last p _).symm

open scoped Classical in
/-- Expanding the glued vacuum over tuples of residue classes $`y` for the {lean}`p` double lifts.
-/
theorem gluedVacuum_eq_sum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x =
      ∑ y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N,
        PiTensorProduct.tprod ℂ fun i : Fin p ↦
          W.finHeisenbergOp (s (2 * i)) (poleColumn P N (last i) (y i))
              (W.chainTranslate c s x (2 * i)) ⊗ₜ[ℂ]
            W.finHeisenbergOp (s (2 * i + 1)) (poleRow P N (last ((i : ℕ) + 1)) (y i))
              (W.chainTranslate c s x (2 * i + 1)) := by
  simp_rw [gluedVacuum_def, doubleLiftGluing_tmul]
  rw [MultilinearMap.map_sum_finset]
  simp only [Fintype.piFinset_univ]

/-- The *glued tensor* of a finitely supported coefficient function $`\Psi` on translations:
$`\operatorname{Glue}(\Psi) = \sum_x \Psi(x) \cdot \operatorname{gluedVacuum}(x)`. -/
noncomputable def gluedTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) : (ChainTranslation E X →₀ ℂ) →ₗ[ℂ] W.ChainTensor s p :=
  Finsupp.linearCombination ℂ (W.gluedVacuum P N c s last p)

/-- The glued tensor of {lean}`Ψ` is $`\sum_x \Psi(x) \cdot \operatorname{gluedVacuum}(x)`. -/
theorem gluedTensor_apply (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (Ψ : ChainTranslation E X →₀ ℂ) :
    W.gluedTensor P N c s last p Ψ = Ψ.sum fun x a ↦ a • W.gluedVacuum P N c s last p x :=
  Finsupp.linearCombination_apply _ _

/-- The glued tensor of a single coefficient {lean}`a` at {lean}`x` is
$`a \cdot \operatorname{gluedVacuum}(x)`. -/
@[simp]
theorem gluedTensor_single (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) (a : ℂ) :
    W.gluedTensor P N c s last p (Finsupp.single x a) = a • W.gluedVacuum P N c s last p x :=
  Finsupp.linearCombination_single _ _ _

/-- The glued tensor map is the composite of {name}`chainGluing` with {name}`plainTensor`. -/
theorem gluedTensor_eq_chainGluing_comp_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) :
    W.gluedTensor P N c s last p = (W.chainGluing P N s last p).comp (W.plainTensor c s p) := by
  ext x
  simp [gluedVacuum_eq_chainGluing_plainVacuum]

/-- The glued tensor of {lean}`Ψ` is the image of the plain tensor of {lean}`Ψ` under
{name}`chainGluing`. -/
theorem gluedTensor_eq_chainGluing_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (Ψ : ChainTranslation E X →₀ ℂ) :
    W.gluedTensor P N c s last p Ψ = W.chainGluing P N s last p (W.plainTensor c s p Ψ) :=
  LinearMap.congr_fun (W.gluedTensor_eq_chainGluing_comp_plainTensor P N c s last p) Ψ


end WeilData

end TauCeti
