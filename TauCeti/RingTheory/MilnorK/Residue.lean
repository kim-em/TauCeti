/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.SerreAlgebra
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre's map, residues and specializations of Milnor K-theory

Let $`v : F \to \mathbb{Z}^{m0}` be a valuation on a field $`F` with valuation ring $`\mathcal{O}_v`
and residue field $`k`, and let $`t \in F^x` have order one, so that every $`f \in F^x` is uniquely
$`f = u t^i` with $`u` a unit of $`\mathcal{O}_v` and $`i = \operatorname{ord}_v f`. *Serre's map*
sends $`f` to $`\{\bar u\} + i \Pi` in Serre's algebra $`L(k) = K_*^M(k) \oplus K_*^M(k) \Pi`
({name}`TauCeti.SerreAlgebra`). This assignment is additive and kills the Steinberg products:
$`d_t(r) d_t(1 - r) = 0` for $`r \ne 0, 1`. The relation $`\Pi \Pi = \{-1\} \Pi` of $`L(k)` is
needed for the case $`\operatorname{ord}_v r < 0`, which reduces to $`d_t(x) d_t(-x) = 0`. By the
universal property of the Milnor K-ring it therefore extends to a ring homomorphism
$`d_t : K_*^M(F) \to L(k)` ({forward}`Valuation.serreMap`), which respects the gradings.

Writing $`d_t(x) = \lambda_t(x) + \partial_v(x) \Pi` with $`\Pi` on the right defines

* the *specialization* $`\lambda_t : K_n^M(F) \to K_n^M(k)`
  ({forward}`Valuation.milnorSpecialization`), a ring homomorphism with
  $`\lambda_t\{u_1 t^{i_1}, \ldots, u_n t^{i_n}\} = \{\bar u_1, \ldots, \bar u_n\}`; it depends on
  $`t`;
* the *residue* $`\partial_v : K_{n+1}^M(F) \to K_n^M(k)` ({forward}`Valuation.milnorResidue`), an
  additive map with $`\partial_v\{u_1, \ldots, u_n, t\} = \{\bar u_1, \ldots, \bar u_n\}` and
  $`\partial_v\{u_1, \ldots, u_n\} = 0` for units $`u_i` of $`\mathcal{O}_v`.

In degree one $`\partial_v\{f\} = \operatorname{ord}_v f`, and in degree two $`\partial_v\{f, g\}`
is the tame symbol {name}`Valuation.tameSymbol`, with no inversion
({forward}`Valuation.milnorResidue_ofUnit_mul_ofUnit`). Both maps are onto in every degree, even
jointly: Serre's map sends $`K_n^M(F)` onto the degree-$`n` piece of $`L(k)`.

Replacing $`t` by another element $`t' = c t` of order one composes Serre's map with the
automorphism $`\Pi \mapsto \Pi - \{\gamma\}` of $`L(k)`, where $`\gamma \in k^x` is the residue of
$`c`. Hence the residue does not depend on $`t`, while the specialization changes as
$`\lambda_{t'}(x) = \lambda_t(x) - \partial_v(x) \{\gamma\}`; in particular the $`\rho`-part
$`\rho_t(x) = \lambda_t(x) + \partial_v(x) \{-1\}` of Serre's map is $`\lambda_{-t}`. Since $`d_t`
is multiplicative, the residue satisfies the product formula
$`\partial_v(x y) = \lambda_t(x) \partial_v(y) + (-1)^j \partial_v(x) \rho_t(y)` for
$`y \in K_j^M(F)`.

Weibel reads the residue off with $`\Pi` on the left, normalized by
$`\{t, u_2, \ldots, u_n\} \mapsto \{\bar u_2, \ldots, \bar u_n\}`; since
$`\Pi y = (-1)^{n - 1} y \Pi` for $`y \in K_{n-1}^M(k)`, his residue is $`(-1)^{n-1} \partial_v` on
$`K_n^M(F)`.

## Main definitions

* {forward}`Valuation.serreMap` applied to $`v`, $`t` and the order hypothesis $`\mathrm{ht}`:
  Serre's ring homomorphism $`d_t : K_*^M(F) \to L(k)`.
* {forward}`Valuation.milnorSpecialization` applied to $`v`, $`t` and $`\mathrm{ht}`: the
  specialization $`\lambda_t : K_*^M(F) \to K_*^M(k)`.
* {forward}`Valuation.milnorResidue` applied to $`v`, $`t` and $`\mathrm{ht}`: the residue
  $`\partial_v : K_*^M(F) \to K_*^M(k)`, lowering degrees by one.

## Main results

* {forward}`Valuation.serreMap_ofUnit`: $`d_t\{f\} = \{\bar u\} + \operatorname{ord}_v f \cdot \Pi`.
* {forward}`Valuation.serreMap_ofUnit_mul_ofUnit`:
  $`d_t\{f, g\} = \{\bar u_f, \bar u_g\} + \{\partial_v\{f, g\}\} \Pi`, where $`\partial_v\{f, g\}`
  is the tame symbol.
* {forward}`Valuation.C_milnorSpecialization_add_C_milnorResidue_mul_X`:
  $`d_t(x) = \lambda_t(x) + \partial_v(x) \Pi`.
* {forward}`Valuation.milnorSpecialization_symbol`,
  {forward}`Valuation.milnorResidue_symbol_of_forall_ord_eq_zero`,
  {forward}`Valuation.milnorResidue_symbol_append_singleton`: the values on symbols.
* {forward}`Valuation.milnorResidue_eq_zero_of_mem_span`: the residue kills the span of the symbols
  of units of the valuation ring.
* {forward}`Valuation.milnorResidue_ofUnit`, {forward}`Valuation.milnorResidue_ofUnit_mul_ofUnit`:
  in degree one the residue is the order, in degree two the tame symbol.
* {forward}`Valuation.milnorSpecialization_mem_degree`,
  {forward}`Valuation.milnorResidue_mem_degree`: $`\lambda_t` preserves degrees and $`\partial_v`
  lowers them by one.
* {forward}`Valuation.milnorSpecialization_surjOn_degree`,
  {forward}`Valuation.milnorResidue_surjOn_degree`: both maps are onto in every degree.
* {forward}`Valuation.serreMap_surjOn_degree`: they are jointly onto, that is Serre's map sends
  $`K_n^M(F)` onto the degree-$`n` piece $`K_n^M(k) \oplus K_{n-1}^M(k) \Pi` of $`L(k)`.
* {forward}`Valuation.serreMap_eq_shift`: Serre's map under a change of the element of order one.
* {forward}`Valuation.milnorResidue_eq_milnorResidue`: the residue does not depend on the
  uniformizer.
* {forward}`Valuation.milnorSpecialization_eq_sub_milnorResidue_mul`:
  $`\lambda_{t'}(x) = \lambda_t(x) - \partial_v(x) \{\gamma\}` for $`t' = c t` with $`\gamma` the
  residue of $`c`; the specialization does depend on the uniformizer.
* {forward}`Valuation.rho_serreMap`: the $`\rho`-part of Serre's map is the specialization
  $`\lambda_{-t}`.
* {forward}`Valuation.serreMap_mul_ofUnit_self`: $`d_t(y \{t\}) = \rho_t(y) \Pi`.
* {forward}`Valuation.milnorResidue_mul`, {forward}`Valuation.milnorResidue_mul_of_mem_degree`: the
  product formula.
* {forward}`Valuation.C_milnorSpecialization_add_X_mul_C_neg_one_pow_mul_milnorResidue`,
  {forward}`Valuation.milnorResidue_symbol_cons`: comparison with Weibel's normalization of the
  residue.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.3 and its proof, Exercises III.7.1 and III.7.10.
* C. A. Weibel, _Corrections to The K-book_, errata list for the published version, entry for
  p. 280, Exercise III.7.1: the residue is independent of the uniformizer, the specialization is
  not.
* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), 318–344, Lemma 2.1,
  where the construction is attributed to Serre.
-/

public section

open TauCeti MilnorK

open scoped WithZero

namespace Valuation

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-! ### Serre's map on units -/

/-- Serre's map on field units, $`f \mapsto \{\bar u\} + \operatorname{ord}_v f \cdot \Pi` with
{forward_lean}`ū` the reduced unit part. -/
private noncomputable def serreUnit :
    Additive Fˣ →+ SerreAlgebra (IsLocalRing.ResidueField v.valuationSubring) where
  toFun f := SerreAlgebra.C (ofUnit (v.unitPartResidue t ht f.toMul)) +
    v.ord (f.toMul : F) • SerreAlgebra.X
  map_zero' := by simp
  map_add' f g := by
    simp only [toMul_add, map_mul, ofUnit_mul, map_add, Units.val_mul, ord_units_mul, add_smul]
    abel

private theorem serreUnit_apply (f : Fˣ) :
    v.serreUnit t ht (.ofMul f) = SerreAlgebra.C (ofUnit (v.unitPartResidue t ht f)) +
      v.ord (f : F) • SerreAlgebra.X :=
  (rfl)

/-- The product of two values of Serre's map: its $`\Pi`-coefficient is the tame symbol. -/
private theorem serreUnit_mul_serreUnit (f g : Fˣ) :
    v.serreUnit t ht (.ofMul f) * v.serreUnit t ht (.ofMul g) =
      SerreAlgebra.C (ofUnit (v.unitPartResidue t ht f) * ofUnit (v.unitPartResidue t ht g)) +
        SerreAlgebra.C (ofUnit (v.tameSymbol f g)) * SerreAlgebra.X := by
  rw [v.tameSymbol_eq_unitPart t ht]
  ext
  · simp [serreUnit_apply]
  · simp only [serreUnit_apply, SerreAlgebra.snd_mul, SerreAlgebra.snd_add, SerreAlgebra.fst_add,
      SerreAlgebra.snd_C, SerreAlgebra.fst_C, SerreAlgebra.snd_zsmul, SerreAlgebra.fst_zsmul,
      SerreAlgebra.snd_X, SerreAlgebra.fst_X, map_add, map_zsmul, map_one, involute_ofUnit,
      smul_zero, add_zero, zero_add, zero_mul, mul_one, one_mul, ofUnit_mul, ofUnit_zpow,
      mul_smul_comm, smul_mul_assoc, smul_smul, mul_neg, neg_smul]
    rw [mul_comm (v.ord (g : F))]
    abel

/-- The Steinberg relation for reduced unit parts: if $`r + s = 1` then
$`\{\bar u_r, \bar u_s\} = 0` in $`K_2^M(k)`. -/
private theorem ofUnit_mul_ofUnit_unitPartResidue_of_add_eq_one {r s : Fˣ}
    (h : (r : F) + s = 1) :
    ofUnit (v.unitPartResidue t ht r) * ofUnit (v.unitPartResidue t ht s) = 0 := by
  have swap {r s : Fˣ}
      (h : ofUnit (v.unitPartResidue t ht s) * ofUnit (v.unitPartResidue t ht r) = 0) :
      ofUnit (v.unitPartResidue t ht r) * ofUnit (v.unitPartResidue t ht s) = 0 := by
    rw [ofUnit_mul_ofUnit_comm, h, neg_zero]
  have pos {r s : Fˣ} (h : (r : F) + s = 1) (hr : 0 < v.ord (r : F)) :
      ofUnit (v.unitPartResidue t ht r) * ofUnit (v.unitPartResidue t ht s) = 0 := by
    rw [v.unitPartResidue_eq_one_of_add_eq_one t ht h hr, ofUnit_one, mul_zero]
  -- For `ord_v r < 0` write `s = -r (1 - r⁻¹)`, where `1 - r⁻¹` has reduced unit part `1`.
  have neg {r s : Fˣ} (h : (r : F) + s = 1) (hr : v.ord (r : F) < 0) :
      ofUnit (v.unitPartResidue t ht r) * ofUnit (v.unitPartResidue t ht s) = 0 := by
    have hs : s = -r * -(s * r⁻¹) := by
      rw [neg_mul_neg, mul_left_comm, mul_inv_cancel, mul_one]
    rw [hs, map_mul, unitPartResidue_neg, v.unitPartResidue_eq_one_of_add_eq_one t ht
      (Units.val_inv_add_val_neg_mul_inv_eq_one h)
      (by rw [Units.val_inv_eq_inv_val, ord_inv]; omega), mul_one, ofUnit_mul_ofUnit_neg_self]
  have h' : (s : F) + r = 1 := by rw [add_comm, h]
  rcases lt_trichotomy (v.ord (r : F)) 0 with hr | hr | hr
  · exact neg h hr
  · rcases lt_trichotomy (v.ord (s : F)) 0 with hs | hs | hs
    · exact swap (neg h' hs)
    · -- Both entries are units of the valuation ring, whose residues add up to one.
      rw [unitPartResidue_of_ord_eq_zero _ _ _ hr, unitPartResidue_of_ord_eq_zero _ _ _ hs]
      refine ofUnit_mul_ofUnit_of_add_eq_one ?_
      simp only [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
        ← IsLocalRing.residue_def, ← map_add, ← map_one (IsLocalRing.residue _)]
      exact congrArg _ (Subtype.ext (by simpa using h))
    · exact swap (pos h' hs)
  · exact pos h hr

/-- *Serre's map kills the Steinberg elements*: $`d_t(r) d_t(s) = 0` whenever $`r + s = 1`. -/
private theorem serreUnit_mul_serreUnit_of_add_eq_one {r s : Fˣ} (h : (r : F) + s = 1) :
    v.serreUnit t ht (.ofMul r) * v.serreUnit t ht (.ofMul s) = 0 := by
  rw [serreUnit_mul_serreUnit, ofUnit_mul_ofUnit_unitPartResidue_of_add_eq_one v t ht h,
    v.tameSymbol_of_add_eq_one h, ofUnit_one]
  simp

/-! ### Serre's map on the Milnor K-ring -/

/-- *Serre's map* $`d_t : K_*^M(F) \to L(k)` attached to a valuation {lean}`v` and an element
{lean}`t` of order one: the ring homomorphism into Serre's algebra over the residue field sending
$`\{u t^i\}` to $`\{\bar u\} + i \Pi` for every unit $`u` of the valuation ring
({forward}`Valuation.serreMap_ofUnit`). It is well defined because $`d_t(r) d_t(1 - r) = 0`
({forward}`Valuation.serreMap_ofUnit_mul_ofUnit`, {name}`Valuation.tameSymbol_of_add_eq_one`). -/
noncomputable def serreMap :
    MilnorK F →+* SerreAlgebra (IsLocalRing.ResidueField v.valuationSubring) :=
  MilnorK.lift (v.serreUnit t ht) fun _ _ h ↦ v.serreUnit_mul_serreUnit_of_add_eq_one t ht h

/-- Serre's map on a degree-one class: $`d_t\{f\} = \{\bar u\} + \operatorname{ord}_v f \cdot \Pi`,
where $`f = u t^{\operatorname{ord}_v f}`. -/
@[simp]
theorem serreMap_ofUnit (f : Fˣ) :
    v.serreMap t ht (ofUnit f) = SerreAlgebra.C (ofUnit (v.unitPartResidue t ht f)) +
      v.ord (f : F) • SerreAlgebra.X := by
  rw [serreMap, lift_ofUnit, serreUnit_apply]

/-- Serre's map on a symbol of length two:
$`d_t\{f, g\} = \{\bar u_f, \bar u_g\} + \{\partial_v\{f, g\}\} \Pi`, where $`\partial_v\{f, g\}` is
the tame symbol {name}`Valuation.tameSymbol`. -/
theorem serreMap_ofUnit_mul_ofUnit (f g : Fˣ) :
    v.serreMap t ht (ofUnit f * ofUnit g) =
      SerreAlgebra.C (ofUnit (v.unitPartResidue t ht f) * ofUnit (v.unitPartResidue t ht g)) +
        SerreAlgebra.C (ofUnit (v.tameSymbol f g)) * SerreAlgebra.X := by
  rw [map_mul, serreMap_ofUnit, serreMap_ofUnit, ← serreUnit_apply, ← serreUnit_apply,
    serreUnit_mul_serreUnit]

/-- Serre's map sends a symbol of units of the valuation ring to the symbol of their residues. -/
theorem serreMap_symbol_of_forall_ord_eq_zero {l : List Fˣ}
    (hl : ∀ f ∈ l, v.ord (f : F) = 0) :
    v.serreMap t ht (symbol l) = SerreAlgebra.C (symbol (l.map (v.unitPartResidue t ht))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [symbol_cons, map_mul, ih fun f hf ↦ hl f (List.mem_cons_of_mem a hf), serreMap_ofUnit,
      hl a List.mem_cons_self, zero_smul, add_zero, ← map_mul, List.map_cons, symbol_cons]

/-- Serre's map is graded: it sends $`K_n^M(F)` into the degree-{lean}`n` piece of $`L(k)`. -/
theorem serreMap_mem_degree {n : ℕ} {x : MilnorK F} (hx : x ∈ MilnorK.degree F n) :
    v.serreMap t ht x ∈ SerreAlgebra.degree _ n :=
  MilnorK.lift_mem_of_mem_degree _ _ (fun _ ↦ add_mem
    (SerreAlgebra.C_mem_degree (ofUnit_mem_degree_one _))
    (zsmul_mem SerreAlgebra.X_mem_degree_one _)) hx

/-! ### The specialization -/

/-- The *specialization* $`\lambda_t : K_*^M(F) \to K_*^M(k)` attached to {lean}`v` and an element
{lean}`t` of order one: the $`\Pi`-free part of Serre's map {name}`Valuation.serreMap`. It is the
ring homomorphism sending $`\{u t^i\}` to $`\{\bar u\}`
({forward}`Valuation.milnorSpecialization_ofUnit`). It depends on the choice of {lean}`t`: replacing
{lean}`t` by $`c t` changes the reduced unit part of {lean}`t` from $`1` to the residue of
$`c^{-1}`. -/
noncomputable def milnorSpecialization :
    MilnorK F →+* MilnorK (IsLocalRing.ResidueField v.valuationSubring) :=
  SerreAlgebra.fstHom.comp (v.serreMap t ht)

theorem milnorSpecialization_apply (x : MilnorK F) :
    v.milnorSpecialization t ht x = (v.serreMap t ht x).fst := by
  simp [milnorSpecialization]

/-- $`\lambda_t\{u t^i\} = \{\bar u\}`. -/
@[simp]
theorem milnorSpecialization_ofUnit (f : Fˣ) :
    v.milnorSpecialization t ht (ofUnit f) = ofUnit (v.unitPartResidue t ht f) := by
  simp [milnorSpecialization_apply]

/-- $`\lambda_t\{u_1 t^{i_1}, \ldots, u_n t^{i_n}\} = \{\bar u_1, \ldots, \bar u_n\}`. -/
@[simp]
theorem milnorSpecialization_symbol (l : List Fˣ) :
    v.milnorSpecialization t ht (symbol l) = symbol (l.map (v.unitPartResidue t ht)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [symbol_cons, ih]

/-- The specialization preserves degrees. -/
theorem milnorSpecialization_mem_degree {n : ℕ} {x : MilnorK F} (hx : x ∈ MilnorK.degree F n) :
    v.milnorSpecialization t ht x ∈ MilnorK.degree _ n := by
  rw [milnorSpecialization_apply]
  exact SerreAlgebra.fst_mem_degree (v.serreMap_mem_degree t ht hx)

/-! ### The residue -/

/-- The *residue* $`\partial_v : K_*^M(F) \to K_*^M(k)` of Milnor K-theory: the coefficient, with
$`\Pi` on the right, of Serre's map {name}`Valuation.serreMap`. It lowers degrees by one
({forward}`Valuation.milnorResidue_mem_degree`), sends $`\{u_1, \ldots, u_n, t\}` to
$`\{\bar u_1, \ldots, \bar u_n\}` and kills symbols of units of the valuation ring. In degree one it
is the order ({forward}`Valuation.milnorResidue_ofUnit`) and in degree two the tame symbol
({forward}`Valuation.milnorResidue_ofUnit_mul_ofUnit`). -/
noncomputable def milnorResidue :
    MilnorK F →+ MilnorK (IsLocalRing.ResidueField v.valuationSubring) where
  toFun x := (v.serreMap t ht x).snd
  map_zero' := by simp
  map_add' x y := by simp

theorem milnorResidue_apply (x : MilnorK F) :
    v.milnorResidue t ht x = (v.serreMap t ht x).snd :=
  (rfl)

/-- Serre's map splits as $`d_t(x) = \lambda_t(x) + \partial_v(x) \Pi`. -/
theorem C_milnorSpecialization_add_C_milnorResidue_mul_X (x : MilnorK F) :
    SerreAlgebra.C (v.milnorSpecialization t ht x) +
      SerreAlgebra.C (v.milnorResidue t ht x) * SerreAlgebra.X = v.serreMap t ht x := by
  rw [milnorSpecialization_apply, milnorResidue_apply, SerreAlgebra.C_fst_add_C_snd_mul_X]

/-- In degree one the residue is the order: $`\partial_v\{f\} = \operatorname{ord}_v f` in
$`K_0^M(k) = \mathbb{Z}`. -/
@[simp]
theorem milnorResidue_ofUnit (f : Fˣ) :
    v.milnorResidue t ht (ofUnit f) = (v.ord (f : F) : MilnorK _) := by
  simp [milnorResidue_apply]

/-- *In degree two the residue is the tame symbol*: $`\partial_v\{f, g\} = \{\partial_v\{f, g\}\}`,
with the tame symbol {name}`Valuation.tameSymbol` read in $`K_1^M(k) = k^\times`, and with no
inversion. -/
@[simp]
theorem milnorResidue_ofUnit_mul_ofUnit (f g : Fˣ) :
    v.milnorResidue t ht (ofUnit f * ofUnit g) = ofUnit (v.tameSymbol f g) := by
  simp [milnorResidue_apply, serreMap_ofUnit_mul_ofUnit]

/-- The residue of a symbol of units of the valuation ring vanishes:
$`\partial_v\{u_1, \ldots, u_n\} = 0`. -/
theorem milnorResidue_symbol_of_forall_ord_eq_zero {l : List Fˣ}
    (hl : ∀ f ∈ l, v.ord (f : F) = 0) : v.milnorResidue t ht (symbol l) = 0 := by
  simp [milnorResidue_apply, v.serreMap_symbol_of_forall_ord_eq_zero t ht hl]

/-- The residue kills every integer combination of symbols whose entries all have order zero: it
vanishes on the span of the symbols of a set {lean}`L` of lists of units of the valuation ring. -/
theorem milnorResidue_eq_zero_of_mem_span {L : Set (List Fˣ)}
    (hL : ∀ l ∈ L, ∀ f ∈ l, v.ord (f : F) = 0) {x : MilnorK F}
    (hx : x ∈ Submodule.span ℤ (symbol '' L)) : v.milnorResidue t ht x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact v.milnorResidue_symbol_of_forall_ord_eq_zero t ht (hL l hl)
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul n _ _ hx => rw [map_zsmul, hx, smul_zero]

/-- $`\partial_v\{u_1, \ldots, u_n, t\} = \{\bar u_1, \ldots, \bar u_n\}` for units $`u_i` of the
valuation ring. -/
theorem milnorResidue_symbol_append_singleton {l : List Fˣ}
    (hl : ∀ f ∈ l, v.ord (f : F) = 0) :
    v.milnorResidue t ht (symbol (l ++ [t])) = symbol (l.map (v.unitPartResidue t ht)) := by
  simp [milnorResidue_apply, symbol_append, v.serreMap_symbol_of_forall_ord_eq_zero t ht hl, ht]

/-- The residue lowers degrees by one: it sends $`K_{n+1}^M(F)` into $`K_n^M(k)`. -/
theorem milnorResidue_mem_degree {n : ℕ} {x : MilnorK F} (hx : x ∈ MilnorK.degree F (n + 1)) :
    v.milnorResidue t ht x ∈ MilnorK.degree _ n :=
  (SerreAlgebra.mem_degree_succ.1 (v.serreMap_mem_degree t ht hx)).2

/-- The residue vanishes in degree zero. -/
theorem milnorResidue_of_mem_degree_zero {x : MilnorK F} (hx : x ∈ MilnorK.degree F 0) :
    v.milnorResidue t ht x = 0 :=
  (SerreAlgebra.mem_degree_zero.1 (v.serreMap_mem_degree t ht hx)).2

/-! ### Change of the element of order one -/

section ChangeOfUniformizer

variable (t' : Fˣ) (ht' : v.ord (t' : F) = 1)

/-- *Serre's map under a change of uniformizer*: if $`t' = c t` with $`c` a unit of the valuation
ring, then $`d_{t'} = \sigma_{\gamma} \circ d_t`, where $`\sigma_{\gamma}` is the automorphism
$`\Pi \mapsto \Pi - \{\gamma\}` of Serre's algebra and $`\gamma`, the residue of $`c`, is the
reduced unit part of {lean}`t'` relative to {lean}`t`. -/
theorem serreMap_eq_shift (x : MilnorK F) :
    v.serreMap t' ht' x = SerreAlgebra.shift (v.unitPartResidue t ht t') (v.serreMap t ht x) := by
  have : v.serreMap t' ht' =
      (SerreAlgebra.shift (v.unitPartResidue t ht t')).toRingHom.comp (v.serreMap t ht) :=
    MilnorK.ringHom_ext fun f ↦ by
      ext <;> simp [v.unitPartResidue_eq_mul_zpow t ht t' ht', ofUnit_mul, ofUnit_zpow,
        sub_eq_add_neg]
  exact RingHom.congr_fun this x

/-- *The residue does not depend on the uniformizer*: $`\partial_v` computed with {lean}`t'` equals
$`\partial_v` computed with {lean}`t`. -/
theorem milnorResidue_eq_milnorResidue : v.milnorResidue t' ht' = v.milnorResidue t ht := by
  ext x
  simp [milnorResidue_apply, v.serreMap_eq_shift t ht t' ht']

/-- *The specialization depends on the uniformizer*: if $`t' = c t` with $`c` a unit of the
valuation ring, then $`\lambda_{t'}(x) = \lambda_t(x) - \partial_v(x) \{\gamma\}`, where $`\gamma`,
the residue of $`c`, is the reduced unit part of {lean}`t'` relative to {lean}`t`. As printed,
Weibel's Exercise III.7.1 asserts that the specialization does not depend on the uniformizer;
Weibel's errata to the K-book correct this to the statement that only the residue is independent of
it. For instance, over $`\mathbb{Q}` at $`5`, $`\lambda_5\{5\} = \{1\} = 0` but
$`\lambda_{10}\{5\} = \{2^{-1}\} = \{3\} \ne 0` in $`K_1^M(\mathbb{F}_5)`. -/
theorem milnorSpecialization_eq_sub_milnorResidue_mul (x : MilnorK F) :
    v.milnorSpecialization t' ht' x =
      v.milnorSpecialization t ht x -
        v.milnorResidue t ht x * ofUnit (v.unitPartResidue t ht t') := by
  simp [milnorSpecialization_apply, milnorResidue_apply, v.serreMap_eq_shift t ht t' ht']

/-- The specialization is unchanged by a uniformizer $`t' = c t` whose residue $`\gamma` of $`c` is
$`1`. -/
theorem milnorSpecialization_eq_of_unitPartResidue_eq_one (h : v.unitPartResidue t ht t' = 1) :
    v.milnorSpecialization t' ht' = v.milnorSpecialization t ht := by
  ext x
  simp [v.milnorSpecialization_eq_sub_milnorResidue_mul t ht t' ht', h]

end ChangeOfUniformizer

/-! ### The $`\rho`-part and the product formula -/

/-- The $`\rho`-part of Serre's map, $`\rho_t(x) = \lambda_t(x) + \partial_v(x) \{-1\}`, is the
specialization for the uniformizer $`-t`; on degree one it sends $`\{u t^m\}` to
$`\{(-1)^m \bar u\}`. -/
theorem rho_serreMap (x : MilnorK F) :
    SerreAlgebra.rho (v.serreMap t ht x) =
      v.milnorSpecialization (-t) (by simpa using ht) x := by
  rw [v.milnorSpecialization_eq_sub_milnorResidue_mul t ht]
  simp [SerreAlgebra.rho_apply, milnorSpecialization_apply, milnorResidue_apply,
    unitPartResidue_neg, sub_eq_add_neg, ← mul_neg, neg_ofUnit_neg_one]

/-- Serre's map sends $`y \{t\}` to $`\rho_t(y) \Pi`, where $`\rho_t = \lambda_{-t}` is the
$`\rho`-part of Serre's map ({name}`Valuation.rho_serreMap`). -/
theorem serreMap_mul_ofUnit_self (y : MilnorK F) :
    v.serreMap t ht (y * ofUnit t) =
      SerreAlgebra.C (v.milnorSpecialization (-t) (by simpa using ht) y) * SerreAlgebra.X := by
  rw [← v.rho_serreMap t ht]
  ext <;> simp [ht]

/-- *The product formula for the residue*:
$`\partial_v(x y) = \lambda_t(x) \partial_v(y) + \partial_v(x) \sigma(\rho_t(y))`, where $`\sigma`
is the grade involution and $`\rho_t = \lambda_{-t}` is the $`\rho`-part of Serre's map
({name}`Valuation.rho_serreMap`). -/
theorem milnorResidue_mul (x y : MilnorK F) :
    v.milnorResidue t ht (x * y) = v.milnorSpecialization t ht x * v.milnorResidue t ht y +
      v.milnorResidue t ht x *
        involute (v.milnorSpecialization (-t) (by simpa using ht) y) := by
  rw [← v.rho_serreMap t ht]
  simp only [milnorResidue_apply, milnorSpecialization_apply, map_mul, SerreAlgebra.snd_mul,
    SerreAlgebra.rho_apply, map_add, involute_ofUnit, neg_ofUnit_neg_one, mul_add, mul_assoc,
    add_assoc]

/-- *The product formula for the residue* on homogeneous elements: for $`y \in K_j^M(F)`,
$`\partial_v(x y) = \lambda_t(x) \partial_v(y) + (-1)^j \partial_v(x) \rho_t(y)`, where
$`\rho_t = \lambda_{-t}` is the $`\rho`-part of Serre's map ({name}`Valuation.rho_serreMap`),
characterized by $`\rho_t\{u t^m\} = \{(-1)^m \bar u\}`. -/
theorem milnorResidue_mul_of_mem_degree (x : MilnorK F) {j : ℕ} {y : MilnorK F}
    (hy : y ∈ MilnorK.degree F j) :
    v.milnorResidue t ht (x * y) = v.milnorSpecialization t ht x * v.milnorResidue t ht y +
      (-1) ^ j * v.milnorResidue t ht x *
        v.milnorSpecialization (-t) (by simpa using ht) y := by
  rw [milnorResidue_mul, involute_of_mem_degree (milnorSpecialization_mem_degree _ _ _ hy),
    mul_neg_one_pow_mul, mul_assoc]

/-- The residue is linear over symbols of units of the valuation ring:
$`\partial_v(\{u_1, \ldots, u_n\} y) = \{\bar u_1, \ldots, \bar u_n\} \partial_v(y)`. -/
theorem milnorResidue_symbol_mul {l : List Fˣ} (hl : ∀ f ∈ l, v.ord (f : F) = 0)
    (y : MilnorK F) :
    v.milnorResidue t ht (symbol l * y) =
      symbol (l.map (v.unitPartResidue t ht)) * v.milnorResidue t ht y := by
  rw [milnorResidue_mul, v.milnorResidue_symbol_of_forall_ord_eq_zero t ht hl, zero_mul, add_zero,
    milnorSpecialization_symbol]

/-! ### Weibel's normalization of the residue -/

/-- Serre's map with $`\Pi` on the left: $`d_t(x) = \lambda_t(x) + \Pi \sigma(\partial_v(x))`, where
$`\sigma` is the grade involution. Thus the residue read off with $`\Pi` on the left, as in Weibel's
Theorem III.7.3, is $`\sigma \circ \partial_v`. -/
theorem C_milnorSpecialization_add_X_mul_C_involute_milnorResidue (x : MilnorK F) :
    SerreAlgebra.C (v.milnorSpecialization t ht x) +
      SerreAlgebra.X * SerreAlgebra.C (involute (v.milnorResidue t ht x)) = v.serreMap t ht x := by
  rw [SerreAlgebra.X_mul_C, involute_involute, C_milnorSpecialization_add_C_milnorResidue_mul_X]

/-- *Residue convention dictionary*: for $`x \in K_{n+1}^M(F)`,
$`d_t(x) = \lambda_t(x) + \Pi ((-1)^n \partial_v(x))`. So the residue read off with $`\Pi` on the
left, as in Weibel's Theorem III.7.3, is $`(-1)^n \partial_v` on $`K_{n+1}^M(F)`. -/
theorem C_milnorSpecialization_add_X_mul_C_neg_one_pow_mul_milnorResidue {n : ℕ} {x : MilnorK F}
    (hx : x ∈ MilnorK.degree F (n + 1)) :
    SerreAlgebra.C (v.milnorSpecialization t ht x) +
      SerreAlgebra.X * SerreAlgebra.C ((-1) ^ n * v.milnorResidue t ht x) = v.serreMap t ht x := by
  rw [← involute_of_mem_degree (v.milnorResidue_mem_degree t ht hx),
    C_milnorSpecialization_add_X_mul_C_involute_milnorResidue]

/-- The residue of a symbol with the uniformizer first:
$`\partial_v\{t, u_1, \ldots, u_n\} = (-1)^n \{\bar u_1, \ldots, \bar u_n\}` for units $`u_i` of the
valuation ring. In Weibel's normalization, with $`\Pi` on the left, this symbol has residue
$`\{\bar u_1, \ldots, \bar u_n\}`. -/
theorem milnorResidue_symbol_cons {l : List Fˣ} (hl : ∀ f ∈ l, v.ord (f : F) = 0) :
    v.milnorResidue t ht (symbol (t :: l)) =
      (-1) ^ l.length * symbol (l.map (v.unitPartResidue t ht)) := by
  have hmap : l.map (v.unitPartResidue (-t) (by simpa using ht)) =
      l.map (v.unitPartResidue t ht) :=
    List.map_congr_left fun f hf ↦ by
      rw [unitPartResidue_of_ord_eq_zero _ _ _ (hl f hf),
        unitPartResidue_of_ord_eq_zero _ _ _ (hl f hf)]
  rw [symbol_cons, milnorResidue_mul, v.milnorResidue_symbol_of_forall_ord_eq_zero t ht hl]
  simp [milnorResidue_ofUnit, ht, milnorSpecialization_symbol, hmap, involute_symbol]

/-! ### Surjectivity -/

/-- Every symbol over the residue field is the reduction of a symbol of units of the valuation
ring. -/
private theorem exists_symbol_lift (l : List (IsLocalRing.ResidueField v.valuationSubring)ˣ) :
    ∃ l' : List Fˣ, (∀ f ∈ l', v.ord (f : F) = 0) ∧ l'.length = l.length ∧
      l'.map (v.unitPartResidue t ht) = l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons c l ih =>
    obtain ⟨l', hl', hlen, hmap⟩ := ih
    obtain ⟨u, rfl⟩ := v.valuationSubring.surjective_unitGroupToResidueFieldUnits c
    refine ⟨(u : Fˣ) :: l', ?_, by simp [hlen], by simp [hmap]⟩
    rintro f (_ | ⟨_, hf⟩)
    · exact (v.mem_unitGroup_iff_ord_eq_zero _).1 u.property
    · exact hl' f hf

/-- The specialization maps $`K_n^M(F)` onto $`K_n^M(k)`. -/
theorem milnorSpecialization_surjOn_degree (n : ℕ) :
    Set.SurjOn (v.milnorSpecialization t ht) (MilnorK.degree F n)
      (MilnorK.degree (IsLocalRing.ResidueField v.valuationSubring) n) := by
  refine surjOn_degree_of_symbol_mem_image (v.milnorSpecialization t ht).toAddMonoidHom
    fun l hl ↦ ?_
  obtain ⟨l', -, hlen, hmap⟩ := v.exists_symbol_lift t ht l
  exact ⟨symbol l', by simpa [hlen, hl] using symbol_mem_degree l', by simp [hmap]⟩

/-- The specialization is onto. -/
theorem milnorSpecialization_surjective : Function.Surjective (v.milnorSpecialization t ht) :=
  surjective_of_symbol_mem_range (v.milnorSpecialization t ht).toAddMonoidHom fun l ↦ by
    obtain ⟨l', -, -, hmap⟩ := v.exists_symbol_lift t ht l
    exact ⟨symbol l', by simp [hmap]⟩

/-- The residue maps $`K_{n+1}^M(F)` onto $`K_n^M(k)`. -/
theorem milnorResidue_surjOn_degree (n : ℕ) :
    Set.SurjOn (v.milnorResidue t ht) (MilnorK.degree F (n + 1))
      (MilnorK.degree (IsLocalRing.ResidueField v.valuationSubring) n) := by
  refine surjOn_degree_of_symbol_mem_image (v.milnorResidue t ht) fun l hl ↦ ?_
  obtain ⟨l', hl', hlen, hmap⟩ := v.exists_symbol_lift t ht l
  refine ⟨symbol (l' ++ [t]), ?_, by rw [milnorResidue_symbol_append_singleton _ _ _ hl', hmap]⟩
  simpa [hlen, hl] using symbol_mem_degree (l' ++ [t])

/-- The residue is onto. -/
theorem milnorResidue_surjective : Function.Surjective (v.milnorResidue t ht) :=
  surjective_of_symbol_mem_range (v.milnorResidue t ht) fun l ↦ by
    obtain ⟨l', hl', -, hmap⟩ := v.exists_symbol_lift t ht l
    exact ⟨symbol (l' ++ [t]), by rw [milnorResidue_symbol_append_singleton _ _ _ hl', hmap]⟩

/-- The specialization and the residue are jointly onto: Serre's map sends $`K_n^M(F)` onto the
degree-{lean}`n` piece $`K_n^M(k) \oplus K_{n-1}^M(k) \Pi` of $`L(k)` (just $`K_0^M(k)` when
$`n = 0`). -/
theorem serreMap_surjOn_degree (n : ℕ) :
    Set.SurjOn (v.serreMap t ht) (MilnorK.degree F n)
      (SerreAlgebra.degree (IsLocalRing.ResidueField v.valuationSubring) n) := by
  intro z hz
  cases n with
  | zero =>
    obtain ⟨hz₁, hz₂⟩ := SerreAlgebra.mem_degree_zero.1 hz
    obtain ⟨x, hx, hx'⟩ := v.milnorSpecialization_surjOn_degree t ht 0 hz₁
    refine ⟨x, hx, SerreAlgebra.ext ?_ ?_⟩
    · rw [← milnorSpecialization_apply, hx']
    · rw [← milnorResidue_apply, milnorResidue_of_mem_degree_zero _ _ _ hx, hz₂]
  | succ n =>
    -- Lift the first component by `λ_t`, then correct the second one by `y {t}`, whose image
    -- is `λ_{-t}(y) Π`.
    obtain ⟨hz₁, hz₂⟩ := SerreAlgebra.mem_degree_succ.1 hz
    obtain ⟨x, hx, hx'⟩ := v.milnorSpecialization_surjOn_degree t ht (n + 1) hz₁
    obtain ⟨y, hy, hy'⟩ := v.milnorSpecialization_surjOn_degree (-t) (by simpa using ht) n
      (sub_mem hz₂ (v.milnorResidue_mem_degree t ht hx))
    refine ⟨x + y * ofUnit t,
      add_mem hx (SetLike.mul_mem_graded hy (ofUnit_mem_degree_one t)), SerreAlgebra.ext ?_ ?_⟩
    · simp [serreMap_mul_ofUnit_self, ← milnorSpecialization_apply, hx']
    · simp [serreMap_mul_ofUnit_self, ← milnorResidue_apply, hy']

end Valuation
