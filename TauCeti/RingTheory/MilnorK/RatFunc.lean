/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
public import TauCeti.FieldTheory.RatFunc.Map
public import TauCeti.RingTheory.Ideal.Span.Comap
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.CoefficientMap
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Support
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.MilnorK.TotalResidue
import TauCeti.RingTheory.Polynomial.Factors
import scripts.DocRoles

set_option doc.verso true

/-!
# The leading-coefficient specialization and the residues of $`K_*^M(F(t))`

Let $`F` be a field. The place at infinity $`P_{\infty}` of the rational function field $`F(t)` has
order $`\operatorname{ord}_{\infty} f = -\deg f`, uniformizer $`t^{-1}` and residue field $`F`. The
specialization of Milnor K-theory at $`P_{\infty}` with respect to $`t^{-1}`, read through the
identification of the residue field with $`F`, is a ring homomorphism

$`\lambda : K_*^M(F(t)) \to K_*^M(F)`,
$`\lambda\{f_1, \ldots, f_n\} = \{\operatorname{lc}(f_1), \ldots, \operatorname{lc}(f_n)\}`,

where $`\operatorname{lc}(f)` is the leading coefficient {name}`RatFunc.leadingCoeffHom` of $`f`,
the quotient of the leading coefficients of the numerator and denominator of $`f`. Indeed the unit
part of $`f` relative to $`t^{-1}` is $`f t^{-\deg f}`, a function of degree $`0` whose value at
infinity is $`\operatorname{lc}(f)`.

Since $`\lambda` sends the symbol of constants $`\{c_1, \ldots, c_n\}` to itself, it retracts the
map $`K_*^M(F) \to K_*^M(F(t))` induced by the inclusion of constants. So this map is a split
injection, in every degree since both maps preserve degrees. This splitting is the first step of the
computation of $`K_n^M(F(t))` by the Bass–Tate (Milnor) exact sequence.

The specialization depends on the uniformizer: with $`c t^{-1}` in place of $`t^{-1}` the degree-one
class $`\{t\}` would specialize to $`\{c\}` rather than to $`0`.

The finite places of $`F(t)` are those of the irreducible polynomials $`\pi`, with residue field
$`F[t]/(\pi)`. The residue of Milnor K-theory at such a place, read through this identification, is
the additive map

$`\partial_\pi : K_*^M(F(t)) \to K_*^M(F[t]/(\pi))`,
$`\partial_\pi\{a_1, \ldots, a_n, \pi\} = \{\bar a_1, \ldots, \bar a_n\}`

for polynomials $`a_i` prime to $`\pi`. These are the components of the boundary map of the
Bass–Tate sequence $`0 \to K_n^M(F) \to K_n^M(F(t)) \to \bigoplus_\pi K_{n-1}^M(F[t]/(\pi)) \to 0`.

The residue at the place at infinity, read through the same identification of its residue field with
$`F`, is the additive map $`\partial_\infty : K_*^M(F(t)) \to K_*^M(F)`, with
$`\partial_\infty\{f\} = -\deg f`. Since a nonzero constant has order zero at every place, all these
residues are linear over $`K_*^M(F)`: for $`x` in the image of $`K_*^M(F)`,
$`\partial_\pi(x y) = \operatorname{res}_\pi(x)\, \partial_\pi(y)`, with
$`\operatorname{res}_\pi(x)` the image of $`x` in $`K_*^M(F[t]/(\pi))`, and
$`\partial_\infty(x y) = x\, \partial_\infty(y)`; in particular $`\partial_\infty` kills that image.

The residues are compatible with extending the constants along a field extension $`F' / F`, not
necessarily finite or algebraic. Write $`\operatorname{res}(y)` for the image in $`K_*^M(F'(t))` of
a class $`y` of $`K_*^M(F(t))`, and let $`q` be an irreducible polynomial over $`F'`. If $`q`
divides an irreducible polynomial $`p` over $`F` in $`F'[t]`, with multiplicity $`e`, then
$`\partial_q(\operatorname{res}(y))` is $`e` times the image of $`\partial_p(y)` under the map
$`F[t]/(p) \to F'[t]/(q)` induced by $`F \to F'`. If $`q` divides no irreducible polynomial over
$`F`, then $`\partial_q(\operatorname{res}(y)) = 0`; so $`\partial_q(\operatorname{res}(y)) = 0` as
soon as $`\partial_p(y) = 0` at every monic irreducible $`p` over $`F` that $`q` divides. At
infinity, $`\partial_\infty(\operatorname{res}(y))` is the image of $`\partial_\infty(y)` in
$`K_*^M(F')`. These are the ramification formula for the residue
({name}`Valuation.milnorResidue_map_algebraMap`) applied to the comparison of orders under the
coefficient map $`F(t) \to F'(t)`
({name}`TauCeti.Place.ord_adicOfIrreducible_mapRingHom_of_dvd_map`,
{name}`TauCeti.Place.ord_adicOfIrreducible_mapRingHom_eq_zero` and
{name}`TauCeti.Place.ord_infty_mapRingHom`).

## Main definitions

* {forward}`TauCeti.MilnorK.leadingCoeffSpecialization` $`F`: the ring homomorphism
  $`\lambda : K_*^M(F(t)) \to K_*^M(F)`.
* {forward}`TauCeti.MilnorK.ratFuncResidue` $`F` hi: the residue
  $`\partial_\pi : K_*^M(F(t)) \to K_*^M(F[t]/(\pi))` at the finite place of an irreducible
  polynomial $`\pi`.
* {forward}`TauCeti.MilnorK.ratFuncInftyResidue` $`F`: the residue
  $`\partial_\infty : K_*^M(F(t)) \to K_*^M(F)` at the place at infinity.
* {forward}`TauCeti.MilnorK.degreeRatFuncInftyResidue` $`F` $`n`: its restriction
  $`\partial_\infty : K_{n+1}^M(F(t)) \to K_n^M(F)` to the graded pieces.

## Main results

* {forward}`TauCeti.MilnorK.map_comp_leadingCoeffSpecialization`: the specialization
  {name}`Valuation.milnorSpecialization` at the place at infinity with respect to $`t^{-1}` is
  $`\lambda` followed by the inclusion of $`F` in the residue field at infinity.
* {forward}`TauCeti.MilnorK.leadingCoeffSpecialization_ofUnit`,
  {forward}`TauCeti.MilnorK.leadingCoeffSpecialization_symbol`:
  $`\lambda\{f_1, \ldots, f_n\} = \{\operatorname{lc}(f_1), \ldots, \operatorname{lc}(f_n)\}`.
* {forward}`TauCeti.MilnorK.leadingCoeffSpecialization_map_C`: $`\lambda` retracts
  $`K_*^M(F) \to K_*^M(F(t))`, which is therefore injective
  ({forward}`TauCeti.MilnorK.map_ratFunc_C_injective`), and $`\lambda` is surjective
  ({forward}`TauCeti.MilnorK.leadingCoeffSpecialization_surjective`).
* {forward}`TauCeti.MilnorK.leadingCoeffSpecialization_mem_degree`: $`\lambda` preserves degrees.
* {forward}`TauCeti.MilnorK.ratFuncResidue_symbol_ofFn_append`,
  {forward}`TauCeti.MilnorK.ratFuncResidue_symbol_of_forall_ord_eq_zero`:
  $`\partial_\pi\{a_1, \ldots, a_n, \pi\} = \{\bar a_1, \ldots, \bar a_n\}`, and $`\partial_\pi`
  kills the symbols of units at $`\pi`.
* {forward}`TauCeti.MilnorK.ratFuncResidue_mem_degree`: $`\partial_\pi` lowers degrees by one.
* {forward}`TauCeti.MilnorK.finite_setOf_ratFuncResidue_ne_zero`: every class of $`K_*^M(F(t))` has
  nonzero residue at only finitely many monic irreducible polynomials.
* {forward}`TauCeti.MilnorK.ratFuncResidue_ofUnit`,
  {forward}`TauCeti.MilnorK.ratFuncInftyResidue_ofUnit`: in degree one the residues are the orders,
  $`\partial_\pi\{f\} = \operatorname{ord}_\pi(f)` and $`\partial_\infty\{f\} = -\deg f`.
* {forward}`TauCeti.MilnorK.ratFuncInftyResidue_ofUnit_mul_ofUnit`: in degree two $`\partial_\infty`
  is the tame symbol at infinity, read through the degrees and leading coefficients.
* {forward}`TauCeti.MilnorK.ratFuncResidue_map_C_mul`,
  {forward}`TauCeti.MilnorK.ratFuncInftyResidue_map_C_mul`,
  {forward}`TauCeti.MilnorK.ratFuncInftyResidue_map_C`: the residues are linear over $`K_*^M(F)`,
  and $`\partial_\infty` kills the image of $`K_*^M(F)`.
* {forward}`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom`,
  {forward}`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom_eq_zero`,
  {forward}`TauCeti.MilnorK.ratFuncInftyResidue_map_ratFuncMapRingHom`: the residues under an
  extension of the constants $`F' / F`, at the finite places and at infinity.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Example III.7.3.2, Example III.6.1.2, Theorem III.7.4 and
  Exercises III.7.7 and III.7.8.
* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), 318–344, §2.
-/

public section

open Polynomial TauCeti.Place

namespace TauCeti.MilnorK

variable (F : Type*) [Field F]

/-- The order of $`t^{-1}` at the place at infinity of $`F(t)` is one. -/
private theorem ord_infty_inv_mk0_X :
    (infty F).valuation.ord (((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ : (RatFunc F)ˣ) :
      RatFunc F) = 1 := by
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Place.ord_valuation, ord_infty_inv_X]

/-- The identification of the residue field at infinity, in the form on which the residue
constructions for the valuation of $`P_{\infty}` take values, with {lean}`F`. -/
private noncomputable def inftyResidueFieldToConst :
    IsLocalRing.ResidueField (infty F).valuation.valuationSubring →+* F :=
  ((inftyResidueFieldEquiv F).symm : (infty F).ResidueField →+* F).comp
    ((infty F).residueFieldEquivValuationSubring.symm :
      IsLocalRing.ResidueField (infty F).valuation.valuationSubring →+* (infty F).ResidueField)

/-- The *leading-coefficient specialization* $`\lambda : K_*^M(F(t)) \to K_*^M(F)`: the ring
homomorphism with
$`\lambda\{f_1, \ldots, f_n\} = \{\operatorname{lc}(f_1), \ldots, \operatorname{lc}(f_n)\}`
({forward}`TauCeti.MilnorK.leadingCoeffSpecialization_symbol`), where $`\operatorname{lc}` is the
leading coefficient {name}`RatFunc.leadingCoeffHom`. It is the specialization of Milnor K-theory at
the place at infinity of $`F(t)` with respect to the uniformizer $`t^{-1}`, read through the
identification of the residue field at infinity with {lean}`F`
({forward}`TauCeti.MilnorK.map_comp_leadingCoeffSpecialization`), and it retracts the map induced by
the inclusion of constants ({forward}`TauCeti.MilnorK.leadingCoeffSpecialization_map_C`). -/
noncomputable def leadingCoeffSpecialization : MilnorK (RatFunc F) →+* MilnorK F :=
  (map (inftyResidueFieldToConst F)).comp
    ((infty F).valuation.milnorSpecialization _ (ord_infty_inv_mk0_X F))

variable {F}

/-- The reduced unit part at infinity of {lean}`f`, relative to $`t^{-1}`, is the leading
coefficient of {lean}`f`: the unit part is $`f t^{-\deg f}`, a function of degree $`0` with the same
leading coefficient. -/
private theorem inftyResidueFieldToConst_unitPartResidue (f : (RatFunc F)ˣ) :
    inftyResidueFieldToConst F
        ((infty F).valuation.unitPartResidue _ (ord_infty_inv_mk0_X F) f) =
      RatFunc.leadingCoeffHom (f : RatFunc F) := by
  set u := (infty F).valuation.unitPart _ (ord_infty_inv_mk0_X F) f
  have hu : ((u : (RatFunc F)ˣ) : RatFunc F).intDegree = 0 := by
    have h := ((infty F).valuation.mem_unitGroup_iff_ord_eq_zero _).1 u.property
    rwa [Place.ord_valuation, ord_infty, neg_eq_zero] at h
  have hlc : RatFunc.leadingCoeffHom ((u : (RatFunc F)ˣ) : RatFunc F) =
      RatFunc.leadingCoeffHom (f : RatFunc F) := by
    simp [u, Units.val_zpow_eq_zpow_val]
  have hmem : ((u : (RatFunc F)ˣ) : RatFunc F) ∈ (infty F).integers :=
    (infty F).mem_integers_iff_ord_nonneg.2 (by rw [ord_infty, hu, neg_zero])
  rw [Valuation.coe_unitPartResidue_eq_residue _ _ _
    (x := ⟨_, (Valuation.mem_valuationSubring_iff _ _).2 ((infty F).mem_integers_iff.1 hmem)⟩) rfl]
  simpa [inftyResidueFieldToConst, residue_infty_eq_algebraMap_leadingCoeff (x := ⟨_, hmem⟩) hu,
    ← inftyResidueFieldEquiv_apply, RatFunc.leadingCoeffHom_apply] using hlc

/-- $`\lambda\{f\} = \{\operatorname{lc}(f)\}`. -/
@[simp]
theorem leadingCoeffSpecialization_ofUnit (f : (RatFunc F)ˣ) :
    leadingCoeffSpecialization F (ofUnit f) =
      ofUnit (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) f) := by
  rw [leadingCoeffSpecialization, RingHom.comp_apply, Valuation.milnorSpecialization_ofUnit,
    map_ofUnit]
  congr 1
  ext
  exact inftyResidueFieldToConst_unitPartResidue f

/-- $`\lambda\{f_1, \ldots, f_n\} = \{\operatorname{lc}(f_1), \ldots, \operatorname{lc}(f_n)\}`. -/
@[simp]
theorem leadingCoeffSpecialization_symbol (l : List (RatFunc F)ˣ) :
    leadingCoeffSpecialization F (symbol l) =
      symbol (l.map (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F))) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [symbol_cons, ih]

/-- The leading-coefficient specialization retracts the map $`K_*^M(F) \to K_*^M(F(t))` induced by
the inclusion of constants. -/
theorem leadingCoeffSpecialization_comp_map_C :
    (leadingCoeffSpecialization F).comp (map (RatFunc.C : F →+* RatFunc F)) = RingHom.id _ :=
  ringHom_ext fun c ↦ by
    rw [RingHom.comp_apply, map_ofUnit, leadingCoeffSpecialization_ofUnit, RingHom.id_apply]
    congr 1
    ext
    simp

/-- $`\lambda` is the identity on the image of $`K_*^M(F)`:
$`\lambda(\operatorname{map}(C, x)) = x`. -/
@[simp]
theorem leadingCoeffSpecialization_map_C (x : MilnorK F) :
    leadingCoeffSpecialization F (map (RatFunc.C : F →+* RatFunc F) x) = x :=
  RingHom.congr_fun leadingCoeffSpecialization_comp_map_C x

/-- The specialization at the place at infinity with respect to the uniformizer $`t^{-1}` is the
leading-coefficient specialization followed by the inclusion of {lean}`F` in the residue field at
infinity. -/
theorem map_comp_leadingCoeffSpecialization {t : (RatFunc F)ˣ}
    (ht : (infty F).valuation.ord (t : RatFunc F) = 1) (htX : (t : RatFunc F) = RatFunc.X⁻¹) :
    (map (((infty F).residueFieldEquivValuationSubring : (infty F).ResidueField →+* _).comp
      (algebraMap F (infty F).ResidueField))).comp (leadingCoeffSpecialization F) =
        (infty F).valuation.milnorSpecialization t ht := by
  obtain rfl : t = (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ :=
    Units.ext (by rw [htX, Units.val_inv_eq_inv_val, Units.val_mk0])
  have h : (((infty F).residueFieldEquivValuationSubring : (infty F).ResidueField →+* _).comp
      (algebraMap F (infty F).ResidueField)).comp (inftyResidueFieldToConst F) = RingHom.id _ := by
    ext y
    simp [inftyResidueFieldToConst, ← inftyResidueFieldEquiv_apply]
  rw [leadingCoeffSpecialization, ← RingHom.comp_assoc, ← map_comp, h, map_id, RingHom.id_comp]

/-- *$`K_*^M(F)` embeds in $`K_*^M(F(t))`*: the map induced by the inclusion of constants is a
split injection, split by {name}`TauCeti.MilnorK.leadingCoeffSpecialization`. -/
theorem map_ratFunc_C_injective :
    Function.Injective (map (RatFunc.C : F →+* RatFunc F)) :=
  Function.LeftInverse.injective leadingCoeffSpecialization_map_C

/-- The leading-coefficient specialization is surjective, with section the map induced by the
inclusion of constants. -/
theorem leadingCoeffSpecialization_surjective :
    Function.Surjective (leadingCoeffSpecialization F) :=
  Function.LeftInverse.surjective leadingCoeffSpecialization_map_C

/-- The leading-coefficient specialization preserves degrees. -/
theorem leadingCoeffSpecialization_mem_degree {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) n) : leadingCoeffSpecialization F x ∈ degree F n :=
  map_mem_degree _ (Valuation.milnorSpecialization_mem_degree _ _ _ hx)

/-! ### Residues at the finite places -/

variable {π : F[X]}

/-- An irreducible polynomial has order one at its own place. -/
private theorem ord_polyUnit_self (hi : Irreducible π) :
    (adicOfIrreducible hi).valuation.ord (RatFunc.polyUnit π hi.ne_zero : RatFunc F) = 1 := by
  rw [Place.ord_valuation, RatFunc.coe_polyUnit, ord_adicOfIrreducible_algebraMap_irreducible hi hi]
  simp

/-- The identification of $`F[t]/(\pi)` with the residue field at {lean}`π`, in the form on which
the residue constructions for the valuation of the place of {lean}`π` take values. -/
private noncomputable def residueFieldToQuotient (hi : Irreducible π) :
    IsLocalRing.ResidueField (adicOfIrreducible hi).valuation.valuationSubring ≃+*
      F[X] ⧸ Ideal.span {π} :=
  (adicOfIrreducible hi).residueFieldEquivValuationSubring.symm.trans
    (adicOfIrreducibleResidueFieldEquiv hi).symm.toRingEquiv

/-- Reduction at a place equal to {lean}`P` is reduction at {lean}`P` followed by the cast between
the residue fields. -/
private theorem residue_eq_cast {P Q : Place F (RatFunc F)} (h : P = Q) (x : P.integers)
    (hx : (x : RatFunc F) ∈ Q.integers) :
    IsLocalRing.residue Q.integers ⟨x, hx⟩ =
      cast (congrArg Place.ResidueField h) (IsLocalRing.residue P.integers x) := by
  subst h
  rfl

/-- The residue at {lean}`π` of a polynomial regular at {lean}`π` is its class modulo {lean}`π`. -/
private theorem residueFieldToQuotient_residue (hi : Irreducible π) (a : F[X])
    (ha : algebraMap F[X] (RatFunc F) a ∈ (adicOfIrreducible hi).valuation.valuationSubring) :
    residueFieldToQuotient hi (IsLocalRing.residue _ ⟨algebraMap F[X] (RatFunc F) a, ha⟩) =
      Ideal.Quotient.mk _ a := by
  -- The only step not handled by `simp`: the place of `π` is `ofPrime` of its height-one prime,
  -- so reduction at it is reduction at `ofPrime` followed by a cast of residue fields.
  have hx : ((algebraMap F[X] (ofPrime F (RatFunc F)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi)).integers a : RatFunc F)) =
      algebraMap F[X] (RatFunc F) a :=
    (IsScalarTower.algebraMap_apply F[X] _ (RatFunc F) a).symm
  have key : IsLocalRing.residue (adicOfIrreducible hi).integers
      ⟨algebraMap F[X] (RatFunc F) a, by rw [integers_def]; exact ha⟩ =
      cast (congrArg Place.ResidueField (adicOfIrreducible_def hi).symm)
        (algebraMap F[X] (ofPrime F (RatFunc F)
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi)).ResidueField a) := by
    rw [algebraMap_residueField, ← residue_eq_cast (adicOfIrreducible_def hi).symm _
      (by rw [hx, integers_def]; exact ha)]
    exact congrArg _ (Subtype.ext hx.symm)
  simpa [residueFieldToQuotient, AlgEquiv.symm_apply_eq] using key

/-- The reduced unit part at {lean}`π` of a polynomial {lean}`a` prime to {lean}`π` is the class of
{lean}`a` modulo {lean}`π`. -/
private theorem residueFieldToQuotient_unitPartResidue (hi : Irreducible π) {a : F[X]}
    {u : (RatFunc F)ˣ} (hu : algebraMap F[X] (RatFunc F) a = u)
    (hord : (adicOfIrreducible hi).valuation.ord (u : RatFunc F) = 0) :
    residueFieldToQuotient hi ((adicOfIrreducible hi).valuation.unitPartResidue
      (RatFunc.polyUnit π hi.ne_zero) (ord_polyUnit_self hi) u : IsLocalRing.ResidueField _) =
      Ideal.Quotient.mk _ a := by
  rw [Valuation.unitPartResidue_of_ord_eq_zero _ _ _ hord,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← IsLocalRing.residue_def,
    ← residueFieldToQuotient_residue hi a (by
      rw [Valuation.mem_valuationSubring_iff_ord_nonneg, hu, hord])]
  congr 2
  ext
  simp [hu]

variable (F) in
/-- *The residue at a finite place of $`F(t)`.* For an irreducible polynomial {lean}`π`, the residue
$`\partial_\pi : K_*^M(F(t)) \to K_*^M(F[t]/(\pi))` of Milnor K-theory
({name}`Valuation.milnorResidue`) at the place of {lean}`π`, read through the identification
{name}`TauCeti.Place.adicOfIrreducibleResidueFieldEquiv` of its residue field with $`F[t]/(\pi)`. It
sends $`\{a_1, \ldots, a_n, \pi\}` to $`\{\bar a_1, \ldots, \bar a_n\}` for polynomials $`a_i` prime
to {lean}`π` ({forward}`TauCeti.MilnorK.ratFuncResidue_symbol_ofFn_append`). -/
noncomputable def ratFuncResidue (hi : Irreducible π) :
    MilnorK (RatFunc F) →+ MilnorK (F[X] ⧸ Ideal.span {π}) :=
  (map (residueFieldToQuotient hi).toRingHom).toAddMonoidHom.comp
    ((adicOfIrreducible hi).valuation.milnorResidue (RatFunc.polyUnit π hi.ne_zero)
      (ord_polyUnit_self hi))

/-- The residue at {lean}`π` kills the symbols of units at {lean}`π`. -/
theorem ratFuncResidue_symbol_of_forall_ord_eq_zero (hi : Irreducible π) {l : List (RatFunc F)ˣ}
    (hl : ∀ f ∈ l, (adicOfIrreducible hi).ord (f : RatFunc F) = 0) :
    ratFuncResidue F hi (symbol l) = 0 := by
  simp only [ratFuncResidue, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [Valuation.milnorResidue_symbol_of_forall_ord_eq_zero _ _ _
    fun f hf ↦ (Place.ord_valuation _ _).trans (hl f hf)]
  simp

/-- $`\partial_\pi\{a_1, \ldots, a_n, \pi\} = \{\bar a_1, \ldots, \bar a_n\}` for polynomials $`a_i`
whose classes {forward_lean}`āᵢ` modulo {lean}`π` are units. -/
theorem ratFuncResidue_symbol_ofFn_append (hi : Irreducible π) {n : ℕ}
    (g : Fin n → (F[X] ⧸ Ideal.span {π})ˣ) (a : Fin n → F[X])
    (hag : ∀ i, Ideal.Quotient.mk _ (a i) = (g i : F[X] ⧸ Ideal.span {π}))
    (u : Fin n → (RatFunc F)ˣ) (hu : ∀ i, algebraMap F[X] (RatFunc F) (a i) = u i)
    (t : (RatFunc F)ˣ) (ht : algebraMap F[X] (RatFunc F) π = t) :
    ratFuncResidue F hi (symbol (List.ofFn u ++ [t])) = symbol (List.ofFn g) := by
  have : Nontrivial (F[X] ⧸ Ideal.span {π}) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hi.not_isUnit)
  have hord (i : Fin n) : (adicOfIrreducible hi).valuation.ord (u i : RatFunc F) = 0 := by
    rw [Place.ord_valuation, ← hu]
    refine ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd hi fun h ↦ (g i).ne_zero ?_
    rw [← hag, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h
  have hl : ∀ f ∈ List.ofFn u, (adicOfIrreducible hi).valuation.ord (f : RatFunc F) = 0 := by
    simp only [List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact hord i
  obtain rfl : t = RatFunc.polyUnit π hi.ne_zero :=
    Units.ext (ht.symm.trans (RatFunc.coe_polyUnit π hi.ne_zero).symm)
  simp only [ratFuncResidue, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [Valuation.milnorResidue_symbol_append_singleton _ _ _ hl]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_symbol, List.map_ofFn]
  congr 2
  funext i
  ext
  exact (residueFieldToQuotient_unitPartResidue hi (hu i) (hord i)).trans (hag i)

/-- The residue at {lean}`π` lowers degrees by one: it sends $`K_{n+1}^M(F(t))` into
$`K_n^M(F[t]/(\pi))`. -/
theorem ratFuncResidue_mem_degree (hi : Irreducible π) {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) (n + 1)) : ratFuncResidue F hi x ∈ degree _ n :=
  map_mem_degree _ (Valuation.milnorResidue_mem_degree _ _ _ hx)

/-- *Finite support of the residues at the finite places of $`F(t)`.* Every class of $`K_*^M(F(t))`
has nonzero residue $`\partial_\pi` at only finitely many monic irreducible polynomials $`\pi`. -/
theorem finite_setOf_ratFuncResidue_ne_zero (x : MilnorK (RatFunc F)) :
    {π : {π : F[X] // π.Monic ∧ Irreducible π} | ratFuncResidue F π.property.2 x ≠ 0}.Finite :=
  (finite_setOf_milnorResidue_ne_zero (fun π ↦ (adicOfIrreducible π.property.2).valuation)
    (fun π ↦ RatFunc.polyUnit π.val π.property.2.ne_zero) (fun π ↦ ord_polyUnit_self π.property.2)
    (fun f ↦ by simpa only [Place.ord_valuation] using
      finite_setOf_ord_adicOfIrreducible_ne_zero (f : RatFunc F)) x).subset
    fun π hπ h ↦ hπ (by simp [ratFuncResidue, h])

/-- In degree one the residue at {lean}`π` is the order at {lean}`π`:
$`\partial_\pi\{f\} = \operatorname{ord}_\pi(f)`. -/
@[simp]
theorem ratFuncResidue_ofUnit (hi : Irreducible π) (f : (RatFunc F)ˣ) :
    ratFuncResidue F hi (ofUnit f) = ((adicOfIrreducible hi).ord (f : RatFunc F) : MilnorK _) := by
  simp [ratFuncResidue, Place.ord_valuation, -valuation_adicOfIrreducible]

/-- A nonzero constant has order zero at the place of an irreducible polynomial. -/
private theorem ord_adicOfIrreducible_C (hi : Irreducible π) (c : Fˣ) :
    (adicOfIrreducible hi).valuation.ord (RatFunc.C (c : F)) = 0 := by
  rw [Place.ord_valuation, ← RatFunc.algebraMap_eq_C]
  exact Place.ord_algebraMap _ _

/-- The specialization at {lean}`π` sends the image of $`x \in K_*^M(F)` to its image in
$`K_*^M(F[t]/(\pi))`. -/
private theorem map_milnorSpecialization_map_C (hi : Irreducible π) (x : MilnorK F) :
    map (residueFieldToQuotient hi).toRingHom ((adicOfIrreducible hi).valuation.milnorSpecialization
        (RatFunc.polyUnit π hi.ne_zero) (ord_polyUnit_self hi)
        (map (RatFunc.C : F →+* RatFunc F) x)) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) x := by
  suffices H : ((map (residueFieldToQuotient hi).toRingHom).comp
      ((adicOfIrreducible hi).valuation.milnorSpecialization (RatFunc.polyUnit π hi.ne_zero)
        (ord_polyUnit_self hi))).comp (map (RatFunc.C : F →+* RatFunc F)) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) from RingHom.congr_fun H x
  refine ringHom_ext fun c ↦ ?_
  simp only [RingHom.comp_apply, map_ofUnit, Valuation.milnorSpecialization_ofUnit]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  refine (residueFieldToQuotient_unitPartResidue hi (a := Polynomial.C (c : F))
    (u := Units.map ((RatFunc.C : F →+* RatFunc F) : F →* RatFunc F) c)
    (by simp [RatFunc.algebraMap_C]) (by simpa using ord_adicOfIrreducible_C hi c)).trans ?_
  rw [← Polynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

/-- *The residue at {lean}`π` is linear over $`K_*^M(F)`*:
$`\partial_\pi(x y) = \operatorname{res}_\pi(x)\, \partial_\pi(y)` for {lean}`x` in the image of
$`K_*^M(F)`, where $`\operatorname{res}_\pi(x)` is the image of {lean}`x` in $`K_*^M(F[t]/(\pi))`.
-/
@[simp]
theorem ratFuncResidue_map_C_mul (hi : Irreducible π) (x : MilnorK F) (y : MilnorK (RatFunc F)) :
    ratFuncResidue F hi (map (RatFunc.C : F →+* RatFunc F) x * y) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) x * ratFuncResidue F hi y := by
  have h0 := Valuation.milnorResidue_map_of_forall_ord_eq_zero (RatFunc.C : F →+* RatFunc F)
    (adicOfIrreducible hi).valuation _ (ord_polyUnit_self hi) (ord_adicOfIrreducible_C hi) x
  rw [← map_milnorSpecialization_map_C hi x]
  simp [ratFuncResidue, Valuation.milnorResidue_mul, h0]

/-! ### The residue at infinity -/

variable (F) in
/-- *The residue at infinity* $`\partial_\infty : K_*^M(F(t)) \to K_*^M(F)`: the residue of Milnor
K-theory ({name}`Valuation.milnorResidue`) at the place at infinity of $`F(t)`, read through the
identification of its residue field with {lean}`F`. It lowers degrees by one
({forward}`TauCeti.MilnorK.ratFuncInftyResidue_mem_degree`), sends $`\{f\}` to the order $`-\deg f`
of $`f` at infinity ({forward}`TauCeti.MilnorK.ratFuncInftyResidue_ofUnit`) and is linear over
$`K_*^M(F)` ({forward}`TauCeti.MilnorK.ratFuncInftyResidue_map_C_mul`). -/
noncomputable def ratFuncInftyResidue : MilnorK (RatFunc F) →+ MilnorK F :=
  (map (inftyResidueFieldToConst F)).toAddMonoidHom.comp
    ((infty F).valuation.milnorResidue _ (ord_infty_inv_mk0_X F))

/-- The residue at infinity lowers degrees by one: it sends $`K_{n+1}^M(F(t))` into $`K_n^M(F)`. -/
theorem ratFuncInftyResidue_mem_degree {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) (n + 1)) : ratFuncInftyResidue F x ∈ degree F n :=
  map_mem_degree _ (Valuation.milnorResidue_mem_degree _ _ _ hx)

variable (F) in
/-- The residue at infinity $`\partial_\infty : K_{n+1}^M(F(t)) \to K_n^M(F)` in degree $`n + 1`:
the restriction of {name}`TauCeti.MilnorK.ratFuncInftyResidue` to the graded pieces
({forward}`TauCeti.MilnorK.coe_degreeRatFuncInftyResidue_apply`). -/
noncomputable def degreeRatFuncInftyResidue (n : ℕ) :
    degree (RatFunc F) (n + 1) →ₗ[ℤ] degree F n :=
  (ratFuncInftyResidue F).toIntLinearMap.restrict fun _ hx ↦ ratFuncInftyResidue_mem_degree hx

/-- Read in $`K_*^M(F)`, the residue at infinity in degree $`n + 1` is $`\partial_\infty`. -/
@[simp]
theorem coe_degreeRatFuncInftyResidue_apply {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    (degreeRatFuncInftyResidue F n y : MilnorK F) = ratFuncInftyResidue F y :=
  LinearMap.coe_restrict_apply _ y

/-- In degree one the residue at infinity is the order at infinity:
$`\partial_\infty\{f\} = -\deg f`. -/
@[simp]
theorem ratFuncInftyResidue_ofUnit (f : (RatFunc F)ˣ) :
    ratFuncInftyResidue F (ofUnit f) = -((f : RatFunc F).intDegree : MilnorK F) := by
  simp [ratFuncInftyResidue, Place.ord_valuation, ord_infty]

/-- *The residue at infinity in degree two* is the tame symbol at infinity, read through the leading
coefficients:
$`\partial_\infty\{f, g\} = \{(-1)^{\deg f \deg g} \operatorname{lc}(f)^{-\deg g} \operatorname{lc}(g)^{\deg f}\}`,
where $`\deg` is {name}`RatFunc.intDegree` and $`\operatorname{lc}` is
{name}`RatFunc.leadingCoeffHom`. -/
@[simp]
theorem ratFuncInftyResidue_ofUnit_mul_ofUnit (f g : (RatFunc F)ˣ) :
    ratFuncInftyResidue F (ofUnit f * ofUnit g) =
      ofUnit ((-1) ^ ((f : RatFunc F).intDegree * (g : RatFunc F).intDegree) *
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) f ^
          (-(g : RatFunc F).intDegree) *
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) g ^
          (f : RatFunc F).intDegree) := by
  -- The reduced unit parts relative to `t⁻¹` are the leading coefficients.
  have hlc (h : (RatFunc F)ˣ) : Units.map (inftyResidueFieldToConst F : _ →* F)
      ((infty F).valuation.unitPartResidue _ (ord_infty_inv_mk0_X F) h) =
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) h :=
    Units.ext (inftyResidueFieldToConst_unitPartResidue h)
  simp only [ratFuncInftyResidue, AddMonoidHom.coe_comp, Function.comp_apply,
    Valuation.milnorResidue_ofUnit_mul_ofUnit, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, map_ofUnit]
  -- The tame symbol through the reduced unit parts, with `ord_∞ = -deg`.
  rw [Valuation.tameSymbol_eq_unitPart _ _ (ord_infty_inv_mk0_X F), map_mul, map_mul, map_zpow,
    map_zpow, map_zpow, Units.map_neg_one, hlc, hlc]
  simp only [Place.ord_valuation, ord_infty, neg_mul_neg, neg_neg]

/-- A nonzero constant has order zero at infinity. -/
private theorem ord_infty_C (c : Fˣ) : (infty F).valuation.ord (RatFunc.C (c : F)) = 0 := by
  simp [Place.ord_valuation]

/-- *The residue at infinity is linear over $`K_*^M(F)`*:
$`\partial_\infty(x y) = x\, \partial_\infty(y)` for {lean}`x` in the image of $`K_*^M(F)`. -/
@[simp]
theorem ratFuncInftyResidue_map_C_mul (x : MilnorK F) (y : MilnorK (RatFunc F)) :
    ratFuncInftyResidue F (map (RatFunc.C : F →+* RatFunc F) x * y) =
      x * ratFuncInftyResidue F y := by
  have h0 := Valuation.milnorResidue_map_of_forall_ord_eq_zero (RatFunc.C : F →+* RatFunc F)
    (infty F).valuation _ (ord_infty_inv_mk0_X F) ord_infty_C x
  -- The specialization at infinity is `λ`, which is the identity on the image of `K_*ᴹ(F)`.
  have hspec : map (inftyResidueFieldToConst F) ((infty F).valuation.milnorSpecialization _
      (ord_infty_inv_mk0_X F) (map (RatFunc.C : F →+* RatFunc F) x)) = x := by
    simpa [leadingCoeffSpecialization] using leadingCoeffSpecialization_map_C x
  simp [ratFuncInftyResidue, Valuation.milnorResidue_mul, h0, hspec]

/-- The residue at infinity kills the image of $`K_*^M(F)`. -/
@[simp]
theorem ratFuncInftyResidue_map_C (x : MilnorK F) :
    ratFuncInftyResidue F (map (RatFunc.C : F →+* RatFunc F) x) = 0 := by
  have h1 : ratFuncInftyResidue F 1 = 0 := by
    simp [ratFuncInftyResidue, Valuation.milnorResidue_of_mem_degree_zero, SetLike.one_mem_graded]
  simpa [h1] using ratFuncInftyResidue_map_C_mul x 1

/-! ### Residues under an extension of the constants -/

section ConstantExtension

variable {F' : Type*} [Field F'] [Algebra F F']

/-- A polynomial is regular at the place of an irreducible polynomial: the place is {name}`ofPrime`
of $`(\pi)`, at which the elements of $`F[X]` are integers. -/
private theorem algebraMap_mem_valuationSubring_adicOfIrreducible (hi : Irreducible π) (g : F[X]) :
    algebraMap F[X] (RatFunc F) g ∈ (adicOfIrreducible hi).valuation.valuationSubring := by
  rw [← integers_def, adicOfIrreducible_def]
  exact algebraMap_mem_integers_ofPrime F (RatFunc F) _ g

/-- Read through $`F[t]/(p)` and $`F'[t]/(q)`, the residue-field embedding at a place {lean}`q` of
$`F'(t)` over the place {lean}`p` of $`F(t)` is the map induced by $`F \to F'`: both send the
residue of a polynomial $`g` to the class of $`g` in $`F'[t]/(q)`. -/
private theorem residueFieldToQuotient_comp_algebraMap [Algebra (RatFunc F) (RatFunc F')]
    (hψ : algebraMap (RatFunc F) (RatFunc F') = ratFuncMapRingHom F F') {p : F[X]} {q : F'[X]}
    (hp : Irreducible p) (hq : Irreducible q)
    [(adicOfIrreducible hp).valuation.HasExtension (adicOfIrreducible hq).valuation]
    (hqp : q ∣ p.map (algebraMap F F')) :
    (residueFieldToQuotient hq).toRingHom.comp
        (algebraMap (IsLocalRing.ResidueField (adicOfIrreducible hp).valuation.valuationSubring)
          (IsLocalRing.ResidueField (adicOfIrreducible hq).valuation.valuationSubring)) =
      (Ideal.quotientMap _ (mapRingHom (algebraMap F F'))
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 hqp)).comp
          (residueFieldToQuotient hp).toRingHom := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (residueFieldToQuotient hp z)
  have hgp := algebraMap_mem_valuationSubring_adicOfIrreducible hp g
  have hgq := algebraMap_mem_valuationSubring_adicOfIrreducible hq (g.map (algebraMap F F'))
  -- `z` is the residue of the polynomial `g`, whose image in `F'(t)` is `g` read over `F'`.
  obtain rfl : z = IsLocalRing.residue _ ⟨_, hgp⟩ := (residueFieldToQuotient hp).injective
    (hg.symm.trans (residueFieldToQuotient_residue hp g hgp).symm)
  have hmap : algebraMap (adicOfIrreducible hp).valuation.valuationSubring
      (adicOfIrreducible hq).valuation.valuationSubring ⟨_, hgp⟩ = ⟨_, hgq⟩ :=
    Subtype.ext (by simp only [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq, hψ,
      ratFuncMapRingHom_algebraMap])
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap, hmap,
    residueFieldToQuotient_residue, Ideal.quotientMap_mk, coe_mapRingHom]

/-- *Residues at a place over a finite place.* Let $`F' / F` be a field extension, {lean}`p` an
irreducible polynomial over {lean}`F` and {lean}`q` an irreducible polynomial over {lean}`F'`
dividing {lean}`p` in $`F'[t]` with multiplicity $`e`. Then the residue at {lean}`q` of the image in
$`K_*^M(F'(t))` of a class {lean}`y` of $`K_*^M(F(t))` is $`e` times the image of $`\partial_p(y)`
under the map $`F[t]/(p) \to F'[t]/(q)` induced by $`F \to F'`. This map is
{name}`Ideal.quotientMap`, for the inclusion $`(p) \le (q) \cap F[t]` given by
{name}`Ideal.span_singleton_le_comap_span_singleton_iff`. -/
theorem ratFuncResidue_map_ratFuncMapRingHom {p : F[X]} {q : F'[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hqp : q ∣ p.map (algebraMap F F')) (y : MilnorK (RatFunc F)) :
    ratFuncResidue F' hq (map (ratFuncMapRingHom F F') y) =
      multiplicity q (p.map (algebraMap F F')) •
        map (Ideal.quotientMap _ (mapRingHom (algebraMap F F'))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 hqp)) (ratFuncResidue F hp y) := by
  let _ := ratFuncMapAlgebra F F'
  -- The place of `q` lies over the place of `p`, with ramification index `e`.
  have hord (r : RatFunc F) :
      (adicOfIrreducible hq).valuation.ord (algebraMap (RatFunc F) (RatFunc F') r) =
        multiplicity q (p.map (algebraMap F F')) * (adicOfIrreducible hp).valuation.ord r := by
    rw [Place.ord_valuation, Place.ord_valuation, algebraMap_ratFuncMapAlgebra,
      ratFuncMapRingHom_eq_mapRingHom]
    exact ord_adicOfIrreducible_mapRingHom_of_dvd_map _ _ hp hq hqp r
  have he : (0 : ℤ) < multiplicity q (p.map (algebraMap F F')) := by
    exact_mod_cast multiplicity_pos_of_dvd hqp (.of_not_isUnit hq.not_isUnit
      ((Polynomial.map_ne_zero_iff (algebraMap F F').injective).2 hp.ne_zero))
  have := Valuation.HasExtension.of_ord_algebraMap_eq_mul he hord
  -- The ramification formula for the residue, read through `F[t]/(p)` and `F'[t]/(q)`.
  have key := Valuation.milnorResidue_map_algebraMap (adicOfIrreducible hp).valuation
    (adicOfIrreducible hq).valuation _ (ord_polyUnit_self hp) _ (ord_polyUnit_self hq) hord y
  rw [algebraMap_ratFuncMapAlgebra] at key
  have hmap := RingHom.congr_fun (congrArg map (residueFieldToQuotient_comp_algebraMap
    (algebraMap_ratFuncMapAlgebra F F') hp hq hqp))
    ((adicOfIrreducible hp).valuation.milnorResidue _ (ord_polyUnit_self hp) y)
  simp only [map_comp, RingHom.comp_apply] at hmap
  simp only [ratFuncResidue, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, key, natCast_zsmul, map_nsmul, hmap]

/-- *Vanishing of residues under an extension of the constants.* Let $`F' / F` be a field extension
and {lean}`q` an irreducible polynomial over {lean}`F'`. If a class {lean}`y` of $`K_*^M(F(t))` has
residue zero at every monic irreducible polynomial over {lean}`F` that {lean}`q` divides in
$`F'[t]`, then its image in $`K_*^M(F'(t))` has residue zero at {lean}`q`. In particular this holds
for every {lean}`y` when {lean}`q` divides no irreducible polynomial over {lean}`F`, so that the
place of {lean}`q` is trivial on $`F(t)`. -/
theorem ratFuncResidue_map_ratFuncMapRingHom_eq_zero {q : F'[X]} (hq : Irreducible q)
    {y : MilnorK (RatFunc F)}
    (hy : ∀ p : {p : F[X] // p.Monic ∧ Irreducible p}, q ∣ (p : F[X]).map (algebraMap F F') →
      ratFuncResidue F p.property.2 y = 0) :
    ratFuncResidue F' hq (map (ratFuncMapRingHom F F') y) = 0 := by
  by_cases h : ∃ p : F[X], Irreducible p ∧ q ∣ p.map (algebraMap F F')
  · -- The place of `q` lies over the place of a monic irreducible factor `p₀` of `p`.
    obtain ⟨p, hp, hqp⟩ := h
    obtain ⟨p₀, hp₀⟩ := Factors.exists_dvd_map (algebraMap F F') hp.ne_zero hq.prime hqp
    rw [ratFuncResidue_map_ratFuncMapRingHom p₀.irreducible hq hp₀,
      hy ⟨p₀, p₀.monic, p₀.irreducible⟩ hp₀, map_zero, smul_zero]
  · -- The place of `q` is trivial on `F(t)`.
    have h0 := Valuation.milnorResidue_map_of_forall_ord_eq_zero (ratFuncMapRingHom F F')
      (adicOfIrreducible hq).valuation _ (ord_polyUnit_self hq) (fun r ↦ by
        rw [Place.ord_valuation, ratFuncMapRingHom_eq_mapRingHom]
        exact ord_adicOfIrreducible_mapRingHom_eq_zero _ _ hq (fun p hp hqp ↦ h ⟨p, hp, hqp⟩)
          (r : RatFunc F)) y
    simp only [ratFuncResidue, RingEquiv.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass, Function.comp_apply, h0, map_zero]

/-- The residue at infinity of a constant {lean}`c`, read through the identification of the residue
field at infinity with {lean}`F`, is {lean}`c`. -/
private theorem inftyResidueFieldToConst_residue_algebraMap (c : F)
    (hc : algebraMap F (RatFunc F) c ∈ (infty F).valuation.valuationSubring) :
    inftyResidueFieldToConst F (IsLocalRing.residue _ ⟨algebraMap F (RatFunc F) c, hc⟩) = c := by
  have h : IsLocalRing.residue (infty F).integers
      ⟨algebraMap F (RatFunc F) c, by rw [integers_def]; exact hc⟩ =
        inftyResidueFieldEquiv F c := by
    rw [inftyResidueFieldEquiv_apply, algebraMap_residueField]
    exact congrArg _ (Subtype.ext (coe_algebraMap_constants _ c).symm)
  simpa [inftyResidueFieldToConst] using congrArg (inftyResidueFieldEquiv F).symm h

/-- Read through {lean}`F` and {lean}`F'`, the residue-field embedding at the place at infinity of
$`F'(t)` over that of $`F(t)` is $`F \to F'`, since the residue at infinity of a constant $`c` is
$`c`. -/
private theorem inftyResidueFieldToConst_comp_algebraMap [Algebra (RatFunc F) (RatFunc F')]
    (hψ : algebraMap (RatFunc F) (RatFunc F') = ratFuncMapRingHom F F')
    [(infty F).valuation.HasExtension (infty F').valuation] :
    (inftyResidueFieldToConst F').comp
        (algebraMap (IsLocalRing.ResidueField (infty F).valuation.valuationSubring)
          (IsLocalRing.ResidueField (infty F').valuation.valuationSubring)) =
      (algebraMap F F').comp (inftyResidueFieldToConst F) := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨c, hcz⟩ : ∃ c, inftyResidueFieldToConst F z = c := ⟨_, rfl⟩
  have hc : algebraMap F (RatFunc F) c ∈ (infty F).valuation.valuationSubring :=
    integers_def (infty F) ▸ (infty F).algebraMap_mem_integers c
  have hc' : algebraMap F' (RatFunc F') (algebraMap F F' c) ∈
      (infty F').valuation.valuationSubring :=
    integers_def (infty F') ▸ (infty F').algebraMap_mem_integers _
  -- `z` is the residue of the constant `c`, whose image in `F'(t)` is the constant `c` of `F'`.
  obtain rfl : z = IsLocalRing.residue _ ⟨_, hc⟩ := (inftyResidueFieldToConst F).injective
    (hcz.trans (inftyResidueFieldToConst_residue_algebraMap c hc).symm)
  have hmap : algebraMap (infty F).valuation.valuationSubring (infty F').valuation.valuationSubring
      ⟨_, hc⟩ = ⟨_, hc'⟩ :=
    Subtype.ext (by simp only [RatFunc.algebraMap_eq_C,
      Valuation.HasExtension.coe_algebraMap_valuationSubring_eq, hψ, ratFuncMapRingHom_C])
  rw [RingHom.comp_apply, Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap, hmap,
    inftyResidueFieldToConst_residue_algebraMap, RingHom.comp_apply,
    inftyResidueFieldToConst_residue_algebraMap]

/-- *The residue at infinity under an extension of the constants*: for a field extension $`F' / F`
and $`y \in K_*^M(F(t))`, the residue at infinity of the image of {lean}`y` in $`K_*^M(F'(t))` is
the image of $`\partial_\infty(y)` in $`K_*^M(F')`. The place at infinity of $`F'(t)` lies over that
of $`F(t)`, with ramification index one. -/
@[simp]
theorem ratFuncInftyResidue_map_ratFuncMapRingHom (y : MilnorK (RatFunc F)) :
    ratFuncInftyResidue F' (map (ratFuncMapRingHom F F') y) =
      map (algebraMap F F') (ratFuncInftyResidue F y) := by
  let _ := ratFuncMapAlgebra F F'
  have hord (r : RatFunc F) : (infty F').valuation.ord (algebraMap (RatFunc F) (RatFunc F') r) =
      1 * (infty F).valuation.ord r := by
    rw [Place.ord_valuation, Place.ord_valuation, algebraMap_ratFuncMapAlgebra,
      ratFuncMapRingHom_eq_mapRingHom, ord_infty_mapRingHom, one_mul]
  have := Valuation.HasExtension.of_ord_algebraMap_eq_mul one_pos hord
  -- The ramification formula for the residue with `e = 1`, read through `F` and `F'`.
  have key := Valuation.milnorResidue_map_algebraMap (infty F).valuation (infty F').valuation _
    (ord_infty_inv_mk0_X F) _ (ord_infty_inv_mk0_X F') hord y
  rw [algebraMap_ratFuncMapAlgebra] at key
  have hmap := RingHom.congr_fun (congrArg map (inftyResidueFieldToConst_comp_algebraMap
    (algebraMap_ratFuncMapAlgebra F F')))
    ((infty F).valuation.milnorResidue _ (ord_infty_inv_mk0_X F) y)
  simp only [map_comp, RingHom.comp_apply] at hmap
  simp only [ratFuncInftyResidue, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, key, one_zsmul, hmap]

end ConstantExtension

end TauCeti.MilnorK
