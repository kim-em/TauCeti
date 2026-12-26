/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Coprime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical fractions and fraction graphs for products of valuation subrings

For a valuation subring $`O` of a field $`K`, every $`x : K` is written canonically as
$`\operatorname{numerator}(x) / \operatorname{denominator}(x)` with
$`\operatorname{denominator}(x) = 1` if $`x \in O` and $`x^{-1}` otherwise, and
$`\operatorname{numerator}(x) = x \cdot \operatorname{denominator}(x)`.

For a family of valuation subrings $`O i \subseteq F i` and a ring homomorphism $`f` from
$`\prod_i O(i)` to $`C`, {forward}`TauCeti.ValuationSubring.fractionGraph` applied to $`O` and $`f`
is the subring of $`\left(\prod_i F(i)\right) \times C` consisting of pairs $`(x, c)` witnessed by
$`r, r' \in \prod_i O(i)` with $`f(r)` a unit, $`r' = r \cdot x`, and $`f(r') = f(r) \cdot c`.
Conceptually, {forward}`TauCeti.ValuationSubring.fractionGraph` of $`O` and $`f` is the graph of the
partial value map $`x \mapsto c` induced by $`f`: $`(x, c) \in \operatorname{fractionGraph}(O, f)`
means that $`f` assigns $`x` the _finite value_ $`c` (while the absence of any such $`c` corresponds
to $`x` taking the value $`\infty`). Componentwise coprimality of canonical numerators and
denominators characterizes membership by
$`f(\operatorname{numerator}(x)) = f(\operatorname{denominator}(x)) \cdot c`, showing in particular
that finite values are unique. This fraction graph is the commutative-algebraic ingredient for
constructing spaces of places in proper base change (Scholze §19).

## Main definitions and results

* {forward}`ValuationSubring.denominator`, {forward}`ValuationSubring.numerator`,
  {forward}`ValuationSubring.denominator_of_mem`,
  {forward}`ValuationSubring.coe_denominator_of_notMem`,
  {forward}`ValuationSubring.denominator_ne_zero`, {forward}`ValuationSubring.coe_numerator`,
  {forward}`ValuationSubring.coe_numerator_div_coe_denominator`,
  {forward}`ValuationSubring.numerator_of_mem`, {forward}`ValuationSubring.numerator_of_notMem`:
  canonical denominator and numerator in $`O`.
* {forward}`TauCeti.ValuationSubring.isCoprime_pi_denominator_numerator`,
  {forward}`TauCeti.ValuationSubring.isUnit_map_denominator_iff_dvd_numerator`: componentwise
  coprimality and the unit-vs-divisibility criterion.
* {forward}`TauCeti.ValuationSubring.fractionGraph`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_iff_exists`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_iff`,
  {forward}`TauCeti.ValuationSubring.isUnit_map_denominator_of_mem_fractionGraph`,
  {forward}`TauCeti.ValuationSubring.eq_of_mem_fractionGraph`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_of_forall_mem`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_comp`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_comp_evalRingHom`,
  {forward}`TauCeti.ValuationSubring.mem_fractionGraph_iff_of_mul_eq`: the fraction graph subring
  and its properties.

## References

* P. Scholze, _Étale cohomology of diamonds_, §19 (spaces of places after R. Huber, 1993).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean (the source's declarations in its
namespace New.Variety.ResiduePlace: denominator, numerator, the coprimality lemma for denominator
and numerator, the lemma characterizing when the denominator is a unit, fractionGraph, its
membership lemma, the uniqueness and map lemmas for place graphs, and the membership lemma for
projections).
-/

public section

namespace ValuationSubring

section Single
variable {K : Type*} [Field K] (O : ValuationSubring K)

open scoped Classical in
/-- The canonical denominator of $`x : K` in {lean}`O`: $`1` if $`x \in O`, and $`x^{-1}` otherwise.
-/
noncomputable def denominator (x : K) : O :=
  if h : x ∈ O then 1 else ⟨x⁻¹, (O.mem_or_inv_mem' x).resolve_left h⟩

open scoped Classical in
/-- The canonical numerator of $`x : K` in {lean}`O`: {lean}`x` if $`x \in O`, and $`1` otherwise.
-/
noncomputable def numerator (x : K) : O :=
  if h : x ∈ O then ⟨x, h⟩ else 1

@[simp] theorem denominator_of_mem {x : K} (hx : x ∈ O) : O.denominator x = 1 := by
  simp [denominator, hx]

@[simp] theorem coe_denominator_of_notMem {x : K} (hx : x ∉ O) : (O.denominator x : K) = x⁻¹ := by
  simp [denominator, hx]

@[simp] theorem denominator_ne_zero (x : K) : O.denominator x ≠ 0 := by
  by_cases hx : x ∈ O
  · simp [hx]
  · rw [ne_eq, ← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_denominator_of_notMem O hx]
    exact inv_ne_zero (ne_of_mem_of_not_mem O.zero_mem hx).symm

@[simp] theorem numerator_of_mem {x : K} (hx : x ∈ O) : O.numerator x = ⟨x, hx⟩ := by
  simp [numerator, hx]

@[simp] theorem numerator_of_notMem {x : K} (hx : x ∉ O) : O.numerator x = 1 := by
  simp [numerator, hx]

@[simp] theorem coe_numerator (x : K) : (O.numerator x : K) = x * O.denominator x := by
  by_cases hx : x ∈ O
  · simp [hx]
  · simp [hx, mul_inv_cancel₀ (ne_of_mem_of_not_mem O.zero_mem hx).symm]

theorem coe_numerator_div_coe_denominator (x : K) :
    (O.numerator x : K) / O.denominator x = x := by
  rw [coe_numerator, mul_div_cancel_right₀]
  exact_mod_cast O.denominator_ne_zero x

end Single

end ValuationSubring

namespace TauCeti.ValuationSubring

section Product
variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] (O : ∀ i, ValuationSubring (F i))

/-- Componentwise canonical denominators and numerators are coprime in {lean}`∀ i, O i`. -/
theorem isCoprime_pi_denominator_numerator (x : ∀ i, F i) :
    IsCoprime (fun i ↦ (O i).denominator (x i)) (fun i ↦ (O i).numerator (x i)) := by
  refine ⟨1 - fun i ↦ (O i).numerator (x i), 1, funext fun i ↦ ?_⟩
  by_cases hx : x i ∈ O i <;> simp [hx]

/-- Under {lean}`f : (∀ i, O i) →+* C`, the image of the canonical denominator of {lean}`x` is a
unit iff it divides the image of the canonical numerator. -/
theorem isUnit_map_denominator_iff_dvd_numerator {C : Type*} [CommSemiring C]
    (f : (∀ i, O i) →+* C) (x : ∀ i, F i) :
    IsUnit (f fun i ↦ (O i).denominator (x i)) ↔
      f (fun i ↦ (O i).denominator (x i)) ∣ f (fun i ↦ (O i).numerator (x i)) :=
  ⟨IsUnit.dvd, ((isCoprime_pi_denominator_numerator O x).map f).isUnit_of_dvd⟩

private noncomputable abbrev fractionGraphAlgebra {C : Type*} [CommRing C]
    (f : (∀ i, O i) →+* C) : Algebra (∀ i, O i) ((∀ i, F i) × C) :=
  ((RingHom.pi fun i ↦ (O i).subtype.comp (Pi.evalRingHom (fun j ↦ O j) i)).prod f).toAlgebra

private theorem algebraMap_fractionGraphAlgebra {C : Type*} [CommRing C]
    (f : (∀ i, O i) →+* C) (r : ∀ i, O i) :
    let : Algebra (∀ i, O i) ((∀ i, F i) × C) := fractionGraphAlgebra O f
    algebraMap (∀ i, O i) ((∀ i, F i) × C) r = (fun i ↦ (r i : F i), f r) := by
  dsimp only
  rw [fractionGraphAlgebra, RingHom.algebraMap_toAlgebra, RingHom.prod_apply]
  exact Prod.ext (funext fun i ↦ by simp) (by simp)

/-- The fraction graph of {lean}`f : (∀ i, O i) →+* C`: the subring of {lean}`(∀ i, F i) × C` of
pairs $`(x, c)` witnessed by $`r, r' \in \prod_i O(i)` with $`f(r)` a unit, $`r' = r \cdot x`, and
$`f(r') = f(r) \cdot c`. -/
noncomputable def fractionGraph {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C) :
    Subring ((∀ i, F i) × C) :=
  let : Algebra (∀ i, O i) ((∀ i, F i) × C) := fractionGraphAlgebra O f
  ((⊥ : Subalgebra (∀ i, O i) ((∀ i, F i) × C)).saturation
    ((⊥ : Subalgebra (∀ i, O i) ((∀ i, F i) × C)).toSubmonoid ⊓
      (IsUnit.submonoid C).comap (RingHom.snd (∀ i, F i) C))
    inf_le_left).toSubring

/-- A pair $`(x, c)` lies in {lean}`fractionGraph O f` iff it is witnessed by
$`r, r' \in \prod_i O(i)` with $`f(r)` a unit, $`(r'(i) : F(i)) = (r(i) : F(i)) \cdot x(i)` for all
$`i`, and $`f(r') = f(r) \cdot c`. -/
theorem mem_fractionGraph_iff_exists {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} {c : C} :
    (x, c) ∈ fractionGraph O f ↔
      ∃ r r' : ∀ i, O i, IsUnit (f r) ∧ (∀ i, (r' i : F i) = (r i : F i) * x i) ∧
        f r' = f r * c := by
  let : Algebra (∀ i, O i) ((∀ i, F i) × C) := fractionGraphAlgebra O f
  simp [fractionGraph, Subalgebra.mem_saturation_iff, Algebra.mem_bot,
    IsUnit.mem_submonoid_iff, algebraMap_fractionGraphAlgebra, funext_iff, and_assoc]

/-- A pair $`(x, c)` lies in {lean}`fractionGraph O f` iff
$`f(\operatorname{numerator}(x)) = f(\operatorname{denominator}(x)) \cdot c`. -/
theorem mem_fractionGraph_iff {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} {c : C} :
    (x, c) ∈ fractionGraph O f ↔
      f (fun i ↦ (O i).numerator (x i)) = f (fun i ↦ (O i).denominator (x i)) * c := by
  rw [mem_fractionGraph_iff_exists]
  constructor
  · rintro ⟨r, r', hr, h_fst, h_snd⟩
    have h_key : r * (fun i ↦ (O i).numerator (x i)) = (fun i ↦ (O i).denominator (x i)) * r' := by
      ext i
      simp [h_fst i, mul_left_comm, mul_comm, mul_assoc]
    refine hr.mul_left_cancel ?_
    calc f r * f (fun i ↦ (O i).numerator (x i))
        = f (fun i ↦ (O i).denominator (x i)) * f r' := by rw [← map_mul, h_key, map_mul]
      _ = f r * (f (fun i ↦ (O i).denominator (x i)) * c) := by rw [h_snd, mul_left_comm]
  · intro h
    refine ⟨fun i ↦ (O i).denominator (x i), fun i ↦ (O i).numerator (x i),
      (isUnit_map_denominator_iff_dvd_numerator O f x).mpr ⟨c, h⟩, ?_, h⟩
    intro i
    simp [mul_comm]

/-- If $`(x, c)` lies in {lean}`fractionGraph O f`, then {lean}`f` maps the canonical denominator of
{lean}`x` to a unit. -/
theorem isUnit_map_denominator_of_mem_fractionGraph {C : Type*} [CommRing C]
    {f : (∀ i, O i) →+* C} {x : ∀ i, F i} {c : C} (h : (x, c) ∈ fractionGraph O f) :
    IsUnit (f fun i ↦ (O i).denominator (x i)) :=
  (isUnit_map_denominator_iff_dvd_numerator O f x).mpr ⟨c, (mem_fractionGraph_iff O f).mp h⟩

/-- Every {lean}`x : ∀ i, F i` has at most one finite value in {lean}`fractionGraph O f`. -/
theorem eq_of_mem_fractionGraph {C : Type*} [CommRing C] {f : (∀ i, O i) →+* C}
    {x : ∀ i, F i} {c d : C}
    (hc : (x, c) ∈ fractionGraph O f) (hd : (x, d) ∈ fractionGraph O f) : c = d :=
  (isUnit_map_denominator_of_mem_fractionGraph O hc).mul_left_cancel
    (((mem_fractionGraph_iff O f).mp hc).symm.trans ((mem_fractionGraph_iff O f).mp hd))

/-- On integral points {lean}`x` with $`x i \in O i` for all $`i`, {lean}`fractionGraph O f`
contains the graph of {lean}`f`. -/
@[simp] theorem mem_fractionGraph_of_forall_mem {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} (hx : ∀ i, x i ∈ O i) :
    (x, f fun i ↦ ⟨x i, hx i⟩) ∈ fractionGraph O f := by
  rw [mem_fractionGraph_iff]
  simp [hx, ← Pi.one_def]

/-- Pushing {lean}`(x, c) ∈ fractionGraph O f` along {lean}`k : C →+* C'` gives
{lean}`(x, k c) ∈ fractionGraph O (k.comp f)`. -/
theorem mem_fractionGraph_comp {C C' : Type*} [CommRing C] [CommRing C']
    {f : (∀ i, O i) →+* C} (k : C →+* C') {x : ∀ i, F i} {c : C}
    (h : (x, c) ∈ fractionGraph O f) : (x, k c) ∈ fractionGraph O (k.comp f) := by
  rw [mem_fractionGraph_iff] at h ⊢; simp [h]

/-- For a map factoring through the {lean}`i`-th projection, every {lean}`x` with {lean}`x i ∈ O i`
has value {lean}`ψ ⟨x i, hx⟩` in the fraction graph. -/
theorem mem_fractionGraph_comp_evalRingHom {C : Type*} [CommRing C] (i : ι) (ψ : O i →+* C)
    {x : ∀ i, F i} (hx : x i ∈ O i) :
    (x, ψ ⟨x i, hx⟩) ∈ fractionGraph O (ψ.comp (Pi.evalRingHom (fun j ↦ O j) i)) := by
  rw [mem_fractionGraph_iff]; simp [hx]

/-- Two ring homomorphisms with the same ratio at {lean}`x` assign {lean}`x` the same finite values.
-/
theorem mem_fractionGraph_iff_of_mul_eq {C : Type*} [CommRing C] {f g : (∀ i, O i) →+* C}
    {x : ∀ i, F i}
    (h : f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) =
      g (fun i ↦ (O i).numerator (x i)) * f (fun i ↦ (O i).denominator (x i)))
    {c : C} : (x, c) ∈ fractionGraph O f ↔ (x, c) ∈ fractionGraph O g := by
  have h_imp : ∀ {f g : (∀ i, O i) →+* C},
      f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) =
        g (fun i ↦ (O i).numerator (x i)) * f (fun i ↦ (O i).denominator (x i)) →
      (x, c) ∈ fractionGraph O f → (x, c) ∈ fractionGraph O g := by
    intro f g hfg hf
    have h_unit := isUnit_map_denominator_of_mem_fractionGraph O hf
    rw [mem_fractionGraph_iff] at hf ⊢
    refine h_unit.mul_left_cancel ?_
    calc f (fun i ↦ (O i).denominator (x i)) * g (fun i ↦ (O i).numerator (x i))
        = f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) := by
          rw [hfg, mul_comm]
      _ = f (fun i ↦ (O i).denominator (x i)) * (g (fun i ↦ (O i).denominator (x i)) * c) := by
          rw [hf, mul_right_comm, mul_assoc]
  exact ⟨h_imp h, h_imp h.symm⟩

end Product
end TauCeti.ValuationSubring
