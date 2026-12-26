/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Presentation
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Alternating.ConsCons
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Rham differential

For an $`A`-algebra $`B`, this file constructs the de Rham differential $`d`, an $`A`-linear map
$`\Omega^n \to \Omega^{n+1}`, on the differential forms $`\Omega^n = {\bigwedge}_B^n\, \Omega[B/A]`.
It is characterised by
$`d (c \cdot dv_0 \land \cdots \land dv_{n-1}) = dc \land dv_0 \land \cdots \land dv_{n-1}`, the
coefficient being differentiated into the first slot. The differential is $`A`-linear but in general
not $`B`-linear.

The construction differentiates the free differential symbols,
$`[c; v] \mapsto dc \land dv_0 \land \cdots \land dv_{n-1}`, checks that this kills the relations
among symbols, and descends along the differential-symbol presentation $`S_n / R_n \simeq \Omega^n`,
an $`A`-linear equivalence ({name}`TauCeti.DeRham.symbolQuotientEquiv`).

## Main definitions

* {forward}`TauCeti.DeRham.freeDifferential` $`A` $`B` $`n`: the $`A`-linear map
  $`S_n \to \Omega^{n+1}` on free symbols.
* {forward}`TauCeti.DeRham.d` $`A` $`B` $`n`: the de Rham differential $`\Omega^n \to \Omega^{n+1}`,
  an $`A`-linear map.
* {forward}`TauCeti.DeRham.dlogForm` $`A` $`B` $`u`: the closed ordinary $`1`-form $`u^{-1} du` of a
  unit $`u : B^x`.

## Main results

* {forward}`TauCeti.DeRham.freeDifferential_relations`: the free differential kills every relation.
* {forward}`TauCeti.DeRham.d_elementary`: the value of {forward (full := TauCeti.DeRham.d)}`d` on
  elementary forms.
* {forward}`TauCeti.DeRham.d_smul_of_D_eq_zero`: {forward (full := TauCeti.DeRham.d)}`d` commutes
  with multiplication by scalars with vanishing Kähler differential.
* {forward}`TauCeti.DeRham.d_unique`: the elementary-form rule determines
  {forward (full := TauCeti.DeRham.d)}`d`.
* {forward}`TauCeti.DeRham.d_comp_d`: $`d \circ d = 0`.
* {forward}`TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm`: in degree zero,
  {forward (full := TauCeti.DeRham.d)}`d` is the universal derivation.
* {forward}`TauCeti.DeRham.coe_d`: inside the exterior algebra {name}`ExteriorAlgebra` of
  $`\Omega[B/A]` over $`B`, {forward (full := TauCeti.DeRham.d)}`d` agrees with
  {name}`TauCeti.KaehlerDeRham.extDeriv`.
* {forward}`TauCeti.DeRham.d_algebraMap`: {forward (full := TauCeti.DeRham.d)}`d` in degree zero
  annihilates base-ring constants.
* {forward}`TauCeti.DeRham.d_leibniz`: graded Leibniz rule in the exterior algebra
  {name}`ExteriorAlgebra` of $`\Omega[B/A]` over $`B`.
* {forward}`TauCeti.DeRham.d_smul`: scalar Leibniz rule
  $`d(b \cdot \omega) = Db \land \omega + b \cdot d\omega`.
* {forward}`TauCeti.DeRham.dlogForm_mul`, {forward}`TauCeti.DeRham.unit_smul_dlogForm`,
  {forward}`TauCeti.DeRham.d_dlogForm`: multiplicativity, scaling, and closedness of
  {forward (full := TauCeti.DeRham.dlogForm)}`dlogForm`.

## References

* The Stacks Project, Section 10.132 (Tag 0FKF), the construction of the de Rham complex.
-/

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower Function

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)

public section

/-- The free de Rham differential $`[c; v] \mapsto dc \land dv_0 \land \cdots \land dv_{n-1}` on
differential symbols, an {lean}`A`-linear map {lean}`Symbols A B n →ₗ[A] Forms A B (n + 1)`. -/
noncomputable def freeDifferential : Symbols A B n →ₗ[A] Forms A B (n + 1) :=
  Finsupp.linearCombination A fun p : B × (Fin n → B) =>
    ιMulti B (n + 1) (Fin.cons (D A B p.1) fun i => D A B (p.2 i))

variable {A B n}

/-- The free differential sends $`[c; v]` to $`dc \land dv_0 \land \cdots \land dv_{n-1}`. -/
@[simp]
theorem freeDifferential_sym (c : B) (v : Fin n → B) :
    freeDifferential A B n (sym A c v) =
      ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) := by
  rw [← single_eq_sym]
  simp [freeDifferential]

/-- The free differential kills every relation among differential symbols, so it depends only on
the represented form. -/
theorem freeDifferential_relations :
    symbolRelations A B n ≤ LinearMap.ker (freeDifferential A B n) := by
  -- `Fin.cons` forms of `AlternatingMap.map_vecCons_add` and `AlternatingMap.map_vecCons_smul`,
  -- and their analogues in the slot `i + 1`.
  have cons_add (p q : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) :
      ιMulti B (n + 1) (Fin.cons (p + q) u) =
        ιMulti B (n + 1) (Fin.cons p u) + ιMulti B (n + 1) (Fin.cons q u) :=
    (ιMulti B (n + 1)).map_vecCons_add u p q
  have cons_smul (b : B) (p : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) :
      ιMulti B (n + 1) (Fin.cons (b • p) u) = b • ιMulti B (n + 1) (Fin.cons p u) :=
    (ιMulti B (n + 1)).map_vecCons_smul u b p
  have slot_add (z p q : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) (i : Fin n) :
      ιMulti B (n + 1) (Fin.cons z (update u i (p + q))) =
        ιMulti B (n + 1) (Fin.cons z (update u i p)) +
          ιMulti B (n + 1) (Fin.cons z (update u i q)) := by
    simp only [Fin.cons_update, AlternatingMap.map_update_add]
  have slot_smul (z p : Ω[B⁄A]) (b : B) (u : Fin n → Ω[B⁄A]) (i : Fin n) :
      ιMulti B (n + 1) (Fin.cons z (update u i (b • p))) =
        b • ιMulti B (n + 1) (Fin.cons z (update u i p)) := by
    simp only [Fin.cons_update, AlternatingMap.map_update_smul]
  refine symbolRelations_le (fun c e v => ?_) (fun a c v => ?_) (fun c v i x y => ?_)
    (fun c v i x y => ?_) (fun c v i a => ?_) (fun c v i j hv hij => ?_) <;>
    simp only [LinearMap.mem_ker, map_sub, map_smul, freeDifferential_sym,
      apply_update (fun _ => D A B), map_add, Derivation.leibniz]
  · rw [cons_add, sub_sub, sub_self]
  · rw [Derivation.map_smul, ← algebraMap_smul B a (D A B c), cons_smul, algebraMap_smul,
      sub_self]
  · rw [slot_add, sub_sub, sub_self]
  · have h :=
      (ιMulti B (n + 1)).map_cons_update_add (fun k => D A B (v k)) i (D A B x) (D A B y)
    simp only [slot_add, slot_smul, cons_add, cons_smul]
    linear_combination (norm := module) (-c) • h
  · rw [Derivation.map_algebraMap, Fin.cons_update, AlternatingMap.map_update_zero]
  · exact AlternatingMap.map_eq_zero_of_eq _ _ (i := i.succ) (j := j.succ)
      (by simpa using congrArg (D A B) hv) ((Fin.succ_injective _).ne hij)

variable (A B n)

/-- *The de Rham differential* $`d`, an $`A`-linear map $`\Omega^n \to \Omega^{n+1}`,, the descent
of the free differential along the differential-symbol presentation. It sends
$`c \cdot dv_0 \land \cdots \land dv_{n-1}` to $`dc \land dv_0 \land \cdots \land dv_{n-1}`
({forward}`d_elementary`); it is {lean}`A`-linear, but not {lean}`B`-linear in general. -/
noncomputable def d : Forms A B n →ₗ[A] Forms A B (n + 1) :=
  liftSymbols (freeDifferential A B n) freeDifferential_relations

variable {A B n}

/-- {name}`d` differentiates the coefficient of an elementary form into the first slot:
$`d (c \cdot dv_0 \land \cdots \land dv_{n-1}) = dc \land dv_0 \land \cdots \land dv_{n-1}`. -/
@[simp]
theorem d_elementary (c : B) (v : Fin n → B) :
    d A B n (elementary A c v) =
      ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) := by
  rw [d, liftSymbols_elementary, freeDifferential_sym]

/-- $`d (c \cdot dv_0 \land \cdots \land dv_{n-1})` is the wedge of the differentials of the entries
of {forward_lean}`Fin.cons c v`; this is {name}`d_elementary` with {name}`D` taken entrywise. -/
theorem d_elementary_cons (c : B) (v : Fin n → B) :
    d A B n (elementary A c v) =
      ιMulti B (n + 1) fun i => D A B ((Fin.cons c v : Fin (n + 1) → B) i) := by
  rw [d_elementary]
  exact congrArg (ιMulti B (n + 1)) (Fin.comp_cons (D A B) c v).symm

/-- {name}`d` composed with the evaluation of symbols is the free differential. -/
theorem d_comp_symbolMap : d A B n ∘ₗ symbolMap A B n = freeDifferential A B n :=
  symbols_hom_ext fun c v => by simp

/-- *Uniqueness of the de Rham differential.* An {lean}`A`-linear map $`\Omega^n \to \Omega^{n+1}`
that sends every elementary form $`c \cdot dv_0 \land \cdots \land dv_{n-1}` to
$`dc \land dv_0 \land \cdots \land dv_{n-1}` is {name}`d`. -/
theorem d_unique (f : Forms A B n →ₗ[A] Forms A B (n + 1))
    (hf : ∀ (c : B) (v : Fin n → B),
      f (elementary A c v) =
        ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i))) :
    f = d A B n :=
  forms_hom_ext fun c v => by rw [hf, d_elementary]

/-- *The de Rham differential squares to zero.* -/
@[simp]
theorem d_comp_d : d A B (n + 1) ∘ₗ d A B n = 0 := by
  refine forms_hom_ext fun c v => ?_
  have h : (ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) :
      Forms A B (n + 1)) = elementary A 1 (Fin.cons c v) := by
    rw [elementary_one, Fin.comp_cons, Function.comp_def]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_elementary, h,
    Derivation.map_one_eq_zero]
  exact AlternatingMap.map_coord_zero _ 0 (Fin.cons_zero _ _)

/-- $`d(d(\omega)) = 0`. -/
@[simp]
theorem d_d (ω : Forms A B n) : d A B (n + 1) (d A B n ω) = 0 :=
  LinearMap.congr_fun d_comp_d ω

/-- In degree zero, {name}`d` is the universal derivation: under $`\Omega^0 \simeq B` and
$`\Omega^1 \simeq \Omega[B/A]`, it sends {lean}`b` to {lean}`D A B b`. -/
theorem oneEquiv_d_zeroEquiv_symm (b : B) :
    exteriorPower.oneEquiv B Ω[B⁄A] (d A B 0 ((exteriorPower.zeroEquiv B Ω[B⁄A]).symm b)) =
      D A B b := by
  have h : (exteriorPower.zeroEquiv B Ω[B⁄A]).symm b = elementary A b ![] := by
    rw [LinearEquiv.symm_apply_eq, elementary_def, map_smul, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one]
  rw [h, d_elementary, exteriorPower.oneEquiv_ιMulti, Fin.cons_zero]

/-- Inside {lean}`ExteriorAlgebra B Ω[B⁄A]`, the de Rham differential {name}`d` agrees with
{lean}`TauCeti.KaehlerDeRham.extDeriv A B`. -/
@[simp]
theorem coe_d (ω : Forms A B n) :
    (d A B n ω : ExteriorAlgebra B Ω[B⁄A]) = KaehlerDeRham.extDeriv A B ω := by
  have hext (m : ℕ) (w : Fin m → B) :
      KaehlerDeRham.extDeriv A B (ExteriorAlgebra.ιMulti B m fun i => D A B (w i)) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, KaehlerDeRham.extDeriv_mul,
        KaehlerDeRham.extDeriv_ι_D, zero_mul, zero_add]
      simp [Matrix.vecTail, Function.comp_def, ih]
  induction ω using induction_elementary with
  | zero => simp
  | add ω₁ ω₂ h₁ h₂ => simp [h₁, h₂]
  | elem c v =>
    rw [d_elementary, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      elementary_def, Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe,
      KaehlerDeRham.extDeriv_smul, hext n v, smul_zero, add_zero]
    simp [Matrix.vecTail]

/-- The degree-$`0` de Rham differential annihilates constants from the base ring {lean}`A`. -/
@[simp]
theorem d_algebraMap (a : A) :
    d A B 0 ((exteriorPower.zeroEquiv B Ω[B⁄A]).symm (algebraMap A B a)) = 0 := by
  apply Subtype.ext
  rw [coe_d, exteriorPower.coe_eq_algebraMap_zeroEquiv, LinearEquiv.apply_symm_apply,
    ← IsScalarTower.algebraMap_apply, KaehlerDeRham.extDeriv_algebraMap_base,
    ZeroMemClass.coe_zero]

/-- *Graded Leibniz rule*: inside {lean}`ExteriorAlgebra B Ω[B⁄A]`,
$`d (\alpha \land \beta) = d \alpha \land \beta + (-1)^m \cdot (\alpha \land d \beta)` for
{lean}`α : Forms A B m` and {lean}`β : Forms A B n`. -/
theorem d_leibniz {m n : ℕ} (α : Forms A B m) (β : Forms A B n) :
    (d A B (m + n) (exteriorPower.wedge B Ω[B⁄A] m n α β) :
      ExteriorAlgebra B Ω[B⁄A]) =
      (d A B m α : ExteriorAlgebra B Ω[B⁄A]) * β +
        (-1 : ℤ) ^ m • ((α : ExteriorAlgebra B Ω[B⁄A]) * d A B n β) := by
  rw [coe_d, coe_d, coe_d, exteriorPower.coe_wedge,
    KaehlerDeRham.extDeriv_mul_of_mem_exteriorPower α.property, ← Int.cast_smul_eq_zsmul B]
  simp

/-- *Scalar Leibniz rule*: for $`b : B` and {lean}`ω : Forms A B n`,
$`d(b \cdot \omega) = Db \land \omega + b \cdot d\omega`. -/
theorem d_smul (b : B) (ω : Forms A B n) :
    d A B n (b • ω) =
      TauCeti.ExteriorAlgebra.wedgeLeft (D A B b) n ω + b • d A B n ω :=
  Subtype.ext (by simp [coe_d, KaehlerDeRham.extDeriv_smul])

/-- The de Rham differential commutes with multiplication by a scalar whose Kähler
differential vanishes. -/
theorem d_smul_of_D_eq_zero {b : B} (hb : D A B b = 0) (ω : Forms A B n) :
    d A B n (b • ω) = b • d A B n ω := by
  have hw : TauCeti.ExteriorAlgebra.wedgeLeft (D A B b) n ω = 0 :=
    Subtype.ext (by simp [hb])
  rw [d_smul, hw, zero_add]

section Dlog

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- The *logarithmic differential $`du / u`* of a unit $`u : B^x`, as a closed ordinary $`1`-form
in {lean}`Forms A B 1`. -/
noncomputable def dlogForm (u : Bˣ) : Forms A B 1 :=
  (exteriorPower.oneEquiv B Ω[B⁄A]).symm ((D A B).logDeriv (.ofMul u))

variable {A B}

/-- Under {name}`exteriorPower.oneEquiv`, {lean}`dlogForm A B u` is
{lean}`(D A B).logDeriv (.ofMul u)`. -/
@[simp]
theorem oneEquiv_dlogForm (u : Bˣ) :
    exteriorPower.oneEquiv B Ω[B⁄A] (dlogForm A B u) = (D A B).logDeriv (.ofMul u) :=
  (exteriorPower.oneEquiv B Ω[B⁄A]).apply_symm_apply _

/-- The defining formula of {name}`dlogForm`. -/
theorem dlogForm_def (u : Bˣ) :
    dlogForm A B u = ((u⁻¹ : Bˣ) : B) • exteriorPower.ιMulti B 1 ![D A B (u : B)] := by
  apply (exteriorPower.oneEquiv B Ω[B⁄A]).injective
  simp [dlogForm, Derivation.logDeriv_apply]

/-- In {lean}`ExteriorAlgebra B Ω[B⁄A]`, {lean}`dlogForm A B u` is
{lean}`((u⁻¹ : Bˣ) : B) • ExteriorAlgebra.ι B (D A B u)`. -/
@[simp]
theorem coe_dlogForm (u : Bˣ) :
    (dlogForm A B u : ExteriorAlgebra B Ω[B⁄A]) =
      ((u⁻¹ : Bˣ) : B) • ExteriorAlgebra.ι B (D A B (u : B)) := by
  simp [dlogForm_def, ExteriorAlgebra.ιMulti_apply]

/-- Multiplying {lean}`dlogForm A B u` by $`(u : B)` yields $`du`. -/
@[simp]
theorem unit_smul_dlogForm (u : Bˣ) :
    (u : B) • dlogForm A B u = exteriorPower.ιMulti B 1 ![D A B (u : B)] := by
  apply (exteriorPower.oneEquiv B Ω[B⁄A]).injective
  simp only [map_smul, oneEquiv_dlogForm, Derivation.val_smul_logDeriv,
    exteriorPower.oneEquiv_ιMulti, Matrix.cons_val_zero]

/-- The logarithmic differential of $`1` is $`0`. -/
@[simp]
theorem dlogForm_one : dlogForm A B 1 = 0 := by
  simp [dlogForm]

/-- The logarithmic differential turns multiplication of units into addition:
$`d(u v) / (u v) = du / u + dv / v`. -/
@[simp]
theorem dlogForm_mul (u v : Bˣ) :
    dlogForm A B (u * v) = dlogForm A B u + dlogForm A B v := by
  simp [dlogForm, ofMul_mul]

/-- Every {lean}`dlogForm A B u` is closed: $`d(du / u) = 0`. -/
@[simp]
theorem d_dlogForm (u : Bˣ) : d A B 1 (dlogForm A B u) = 0 := Subtype.ext <| by
  rw [coe_d, coe_dlogForm, TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D, ZeroMemClass.coe_zero]

end Dlog

end

end TauCeti.DeRham
