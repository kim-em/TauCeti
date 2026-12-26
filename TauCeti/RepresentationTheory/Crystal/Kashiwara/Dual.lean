/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a Kashiwara crystal

For a crystal $`B` over a Cartan datum $`D` ({name}`TauCeti.KashiwaraCrystal`), the _dual_ (or
reversed) crystal $`B^\vee = \{b^\vee : b \in B\}` has

* $`\operatorname{wt}(b^\vee) = -\operatorname{wt}(b)`,
* $`\varepsilon_i(b^\vee) = \varphi_i(b)` and $`\varphi_i(b^\vee) = \varepsilon_i(b)`,
* $`e_i(b^\vee) = (f_i(b))^\vee` and $`f_i(b^\vee) = (e_i(b))^\vee`.

Here $`B^\vee` is the crystal {forward}`TauCeti.KashiwaraCrystal.dual` on the same type $`B`, so
$`b^\vee` is $`b` itself. Duality reverses tensor products:
$`(b_1 \otimes b_2)^\vee \mapsto b_2^\vee \otimes b_1^\vee` is a strict isomorphism
$`(B_1 \otimes B_2)^\vee \cong B_2^\vee \otimes B_1^\vee`. It exchanges the two halves of
Kashiwara's tie convention: on a tie $`\varphi_i b_1 = \varepsilon_i b_2` the lowering operator of
$`B_1 \otimes B_2` acts on $`b_2`, and dually the raising operator of $`B_2^\vee \otimes B_1^\vee`
acts on its left factor $`b_2^\vee`.

Duality is an involution, commutes with transport along bijections, and is functorial: a morphism,
strict morphism, embedding or strict isomorphism $`B_1 \to B_2` is one $`B_1^\vee \to B_2^\vee`
through the same map. It preserves seminormality, sends $`T_\lambda` to $`T_{-\lambda}` and fixes
the elementary crystal $`B_i` up to the strict isomorphism $`b_i(n)^\vee \mapsto b_i(-n)`.

When $`B` is the crystal of a based module $`M`, the crystal of $`M` with its action twisted by an
automorphism exchanging the raising and lowering generators is $`B^\vee`; this is how the
lowest-weight modules obtained from $`V(\lambda)` are handled, and tensor products of such crystals
with ordinary ones are read through {forward}`TauCeti.KashiwaraCrystal.StrictIso.dualTensor`.

## Main definitions

* {forward}`TauCeti.KashiwaraCrystal.dual`: the dual crystal $`B^\vee`.
* {forward}`TauCeti.KashiwaraCrystal.StrictIso.dualTensor`: the strict isomorphism
  $`(B_1 \otimes B_2)^\vee \cong B_2^\vee \otimes B_1^\vee`,
  $`(b_1 \otimes b_2)^\vee \mapsto b_2^\vee \otimes b_1^\vee`.
* {forward}`TauCeti.KashiwaraCrystal.Hom.dual`, {forward}`TauCeti.KashiwaraCrystal.StrictIso.dual`:
  the duals of morphisms and strict isomorphisms.
* {forward}`TauCeti.KashiwaraCrystal.StrictIso.dualElementary`: $`B_i^\vee \cong B_i`.

## Main results

* {forward}`TauCeti.KashiwaraCrystal.dual_dual`: duality is an involution.
* {forward}`TauCeti.KashiwaraCrystal.dual_tensor`: $`(B_1 \otimes B_2)^\vee` is the transport of
  $`B_2^\vee \otimes B_1^\vee` along the exchange of factors.
* {forward}`TauCeti.KashiwaraCrystal.dual_ofWeight`: $`T_\lambda^\vee = T_{-\lambda}`.
* {forward}`TauCeti.KashiwaraCrystal.isSeminormal_dual_iff`: $`B^\vee` is seminormal exactly when
  $`B` is.

## References

* M. Kashiwara, _On crystal bases_, CMS Conf. Proc. 16 (1995), §7.4.

The dual crystal and the tensor-reversing isomorphism follow the existing formalization for normal
crystals,
{name (scope := "TauCeti.RepresentationTheory.Crystal.Tensor")}`TauCeti.NormalCrystal.dual` and the
strict morphisms
{name (scope := "TauCeti.RepresentationTheory.Crystal.Tensor")}`TauCeti.NormalCrystal.dualTensor`
and
{name (scope := "TauCeti.RepresentationTheory.Crystal.Tensor")}`TauCeti.NormalCrystal.dualTensorInv`,
adapted to string functions with values in {lean}`WithBot ℤ`.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B₁ B₂ B₃ : Type*}

/-! ### The dual crystal -/

section Dual

variable (c : KashiwaraCrystal D B)

/-- The *dual crystal* $`B^\vee` (Kashiwara's §7.4), on the same type: the weight is negated, and
the raising and lowering operators and the string functions $`\varepsilon_i` and $`\varphi_i` are
exchanged. -/
def dual : KashiwaraCrystal D B where
  wt x := -c.wt x
  e := c.f
  f := c.e
  ε := c.φ
  φ := c.ε
  φ_eq_ε_add i x := by
    rw [c.φ_eq_ε_add, map_neg, LinearMap.neg_apply, add_assoc, ← WithBot.coe_add,
      add_neg_cancel, WithBot.coe_zero, add_zero]
  f_eq_some_iff := c.e_eq_some_iff
  wt_of_e_eq_some h := by rw [c.wt_of_f_eq_some h, neg_sub, sub_eq_neg_add]
  ε_of_e_eq_some h := c.φ_of_f_eq_some h
  e_eq_none_of_ε_eq_bot h := c.f_eq_none_of_φ_eq_bot h

@[simp]
theorem dual_wt (x : B) : c.dual.wt x = -c.wt x := (rfl)

@[simp]
theorem dual_e : c.dual.e = c.f := (rfl)

@[simp]
theorem dual_f : c.dual.f = c.e := (rfl)

@[simp]
theorem dual_ε : c.dual.ε = c.φ := (rfl)

@[simp]
theorem dual_φ : c.dual.φ = c.ε := (rfl)

/-- *Duality is an involution*: $`(B^\vee)^\vee = B`. -/
@[simp]
theorem dual_dual : c.dual.dual = c := by
  ext <;> simp

theorem dual_injective : Function.Injective (dual : KashiwaraCrystal D B → KashiwaraCrystal D B) :=
  Function.Involutive.injective dual_dual

@[simp]
theorem dual_inj {d : KashiwaraCrystal D B} : c.dual = d.dual ↔ c = d :=
  dual_injective.eq_iff

/-- Duality commutes with transport along a bijection. -/
theorem dual_transport (σ : B ≃ B₁) : (c.transport σ).dual = c.dual.transport σ := by
  ext <;> simp

end Dual

/-! ### Duality reverses tensor products -/

section Tensor

variable (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)

namespace StrictIso

/-- *Duality reverses tensor products* (Kashiwara's §7.4): the strict isomorphism
$`(B_1 \otimes B_2)^\vee \cong B_2^\vee \otimes B_1^\vee`,
$`(b_1 \otimes b_2)^\vee \mapsto b_2^\vee \otimes b_1^\vee`. -/
def dualTensor : StrictIso (c.tensor d).dual (d.dual.tensor c.dual) where
  toEquiv := Equiv.prodComm B₁ B₂
  wt_toFun x := by simp [neg_add_rev]
  ε_toFun i x := by simp [max_comm]
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodComm_apply, Prod.swap_prod_mk, dual_e]
    by_cases h : d.ε i x₂ < c.φ i x₁
    · rw [tensor_f_of_lt h, tensor_e_of_lt (c := d.dual) (d := c.dual) (by simpa using h)]
      simp [Option.map_map, Function.comp_def]
    · rw [tensor_f_of_le (not_lt.1 h), tensor_e_of_le (c := d.dual) (d := c.dual)
        (by simpa using not_lt.1 h)]
      simp [Option.map_map, Function.comp_def]

@[simp]
theorem dualTensor_apply (x : B₁ × B₂) : dualTensor c d x = x.swap := (rfl)

@[simp]
theorem dualTensor_symm_apply (x : B₂ × B₁) : (dualTensor c d).symm x = x.swap :=
  (dualTensor c d).injective (by simp)

@[simp]
theorem toEquiv_dualTensor : (dualTensor c d).toEquiv = Equiv.prodComm B₁ B₂ := (rfl)

end StrictIso

/-- *Duality reverses tensor products*: $`(B_1 \otimes B_2)^\vee` is the transport of
$`B_2^\vee \otimes B_1^\vee` along the exchange of factors $`B_2 \times B_1 \simeq B_1 \times B_2`.
-/
theorem dual_tensor :
    (c.tensor d).dual = (d.dual.tensor c.dual).transport (Equiv.prodComm B₂ B₁) :=
  (StrictIso.dualTensor c d).symm.eq_transport.trans (congrArg _ (Equiv.ext fun x => by simp))

end Tensor

/-! ### The crystals $`T_\lambda` and $`B_i` -/

section Examples

variable (D)

/-- The dual of $`T_\lambda` is $`T_{-\lambda}`. -/
@[simp]
theorem dual_ofWeight (μ : X) : (ofWeight D μ).dual = ofWeight D (-μ) := by
  ext <;> simp

namespace StrictIso

variable [DecidableEq ι] (i : ι)

/-- The elementary crystal $`B_i` is self-dual: $`b_i(n)^\vee \mapsto b_i(-n)` is a strict
isomorphism $`B_i^\vee \cong B_i`. -/
def dualElementary : StrictIso (elementary D i).dual (elementary D i) where
  toEquiv := Equiv.neg ℤ
  wt_toFun n := by simp [neg_smul]
  ε_toFun j n := by
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  e_toFun j n := by
    by_cases hj : j = i
    · subst hj
      simp only [Equiv.toFun_as_coe, Equiv.neg_apply, elementary_e_self, dual_e,
        elementary_f_self, Option.map_some, Option.some.injEq]
      omega
    · simp [hj]

@[simp]
theorem dualElementary_apply (n : ℤ) : dualElementary D i n = -n := (rfl)

@[simp]
theorem dualElementary_symm_apply (n : ℤ) : (dualElementary D i).symm n = -n :=
  (dualElementary D i).injective (by simp)

end StrictIso

end Examples

/-! ### Duals of morphisms -/

namespace Hom

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}

/-- A morphism $`B_1 \to B_2` is also a morphism $`B_1^\vee \to B_2^\vee`, through the same map. -/
def dual (ψ : Hom c₁ c₂) : Hom c₁.dual c₂.dual where
  toFun := ψ
  wt_of_toFun_eq_some h := by simp [ψ.wt_of_apply_eq_some h]
  ε_of_toFun_eq_some h := ψ.φ_of_apply_eq_some h
  f_of_toFun_eq_some he h h' := ψ.e_of_apply_eq_some he h h'

@[simp]
theorem dual_apply (ψ : Hom c₁ c₂) (x : B₁) : ψ.dual x = ψ x := (rfl)

@[simp]
theorem coe_dual (ψ : Hom c₁ c₂) : ⇑ψ.dual = ψ := (rfl)

@[simp]
theorem dual_id : (Hom.id c₁).dual = Hom.id c₁.dual :=
  ext fun x => by simp

@[simp]
theorem dual_comp (χ : Hom c₂ c₃) (ψ : Hom c₁ c₂) : (χ.comp ψ).dual = χ.dual.comp ψ.dual :=
  ext fun x => by simp

/-- A morphism is strict on the dual crystals exactly when it is strict. -/
@[simp]
theorem isStrict_dual_iff {ψ : Hom c₁ c₂} : ψ.dual.IsStrict ↔ ψ.IsStrict :=
  ⟨fun h => ⟨h.map_f, h.map_e⟩, fun h => ⟨h.map_f, h.map_e⟩⟩

/-- A morphism is an embedding of the dual crystals exactly when it is an embedding. -/
@[simp]
theorem isEmbedding_dual_iff {ψ : Hom c₁ c₂} : ψ.dual.IsEmbedding ↔ ψ.IsEmbedding := by
  rw [isEmbedding_def, isEmbedding_def, coe_dual]

end Hom

namespace StrictIso

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}

/-- A strict isomorphism $`B_1 \cong B_2` is also a strict isomorphism $`B_1^\vee \cong B_2^\vee`,
through the same bijection. -/
def dual (ψ : StrictIso c₁ c₂) : StrictIso c₁.dual c₂.dual where
  toEquiv := ψ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp

@[simp]
theorem dual_apply (ψ : StrictIso c₁ c₂) (x : B₁) : ψ.dual x = ψ x := (rfl)

@[simp]
theorem dual_symm_apply (ψ : StrictIso c₁ c₂) (y : B₂) : ψ.dual.symm y = ψ.symm y :=
  ψ.dual.injective (by simp)

variable (c₁) in
@[simp]
theorem dual_refl : (StrictIso.refl c₁).dual = StrictIso.refl c₁.dual :=
  ext fun x => by simp

@[simp]
theorem dual_symm (ψ : StrictIso c₁ c₂) : ψ.symm.dual = ψ.dual.symm :=
  ext fun y => ψ.dual.injective (by simp)

@[simp]
theorem dual_trans (ψ : StrictIso c₁ c₂) (χ : StrictIso c₂ c₃) :
    (ψ.trans χ).dual = ψ.dual.trans χ.dual :=
  ext fun x => by simp

@[simp]
theorem toHom_dual (ψ : StrictIso c₁ c₂) : ψ.dual.toHom = ψ.toHom.dual :=
  Hom.ext fun x => by simp

end StrictIso

/-! ### Seminormality -/

/-- *The dual of a seminormal crystal is seminormal*: its $`e_i`- and $`f_i`-strings are the
$`f_i`- and $`e_i`-strings of the original crystal. -/
theorem IsSeminormal.dual {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    c.dual.IsSeminormal :=
  ⟨hc.isSome_iterate_f_iff, hc.isSome_iterate_e_iff⟩

@[simp]
theorem isSeminormal_dual_iff {c : KashiwaraCrystal D B} : c.dual.IsSeminormal ↔ c.IsSeminormal :=
  ⟨fun h => by simpa using h.dual, IsSeminormal.dual⟩

end KashiwaraCrystal

end TauCeti
