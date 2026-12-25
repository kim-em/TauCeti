/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.Topology.Algebra.Valued.Integer

import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.Topology.Algebra.Valued.NormedValued
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{C}_p` is separable and densely normed

The field $`\mathbb{C}_p` of $`p`-adic complex numbers is the completion of an algebraic closure of
$`\mathbb{Q}_p`. It contains the countable set of algebraic numbers, the elements algebraic over
$`\mathbb{Q}`, as a dense subset. Indeed the image of the algebraic closure of $`\mathbb{Q}_p` is
dense, and each of its elements is a limit of algebraic numbers: approximate its minimal polynomial
over $`\mathbb{Q}_p` by one over $`\mathbb{Q}` and take a nearby root
({name}`IsAlgebraic.mem_closure_setOf_isAlgebraic`).

Separability is what makes $`\mathbb{C}_p` fail to be spherically complete, so that the closed unit
disc over $`\mathbb{C}_p` has points of type (4).

Because {name}`PadicAlgCl` $`p` and $`\mathbb{C}_p` are algebraically closed nontrivially normed
fields, their positive norms are dense in $`(0, \infty)`, making both fields densely normed. The
file also compares the valuation with the norm, records $`\|p\| = p^{-1} < 1` (also $`\|p\| < 1` in
{name}`PadicAlgCl` $`p`) and the residue characteristic, provides the integral coefficient inclusion
and topological nilpotence of $`\zeta - 1` for $`p`-th roots of unity, and packages the ring of
integers of {name}`PadicAlgCl` $`p` as a valuation subring.

## Main results

* {forward}`PadicComplex.valuation_coe`: the real value of the valuation is the norm.
* {forward}`PadicComplexInt.mem_iff_norm_le_one`: $`{\mathcal{O}_{\mathbb{C}}}_p` is the closed unit
  ball of the norm.
* {forward}`PadicComplexInt.integers_normedFieldValuation`: $`{\mathcal{O}_{\mathbb{C}}}_p` is the
  ring of integers of $`\mathbb{C}_p` for the norm-induced valuation {name}`NormedField.valuation`.
* {forward}`PadicComplexInt.integerEquiv`: hence the identity ring isomorphism from
  $`{\mathcal{O}_{\mathbb{C}}}_p` to the valuation ring $`\mathcal{O}[\mathbb{C}_p]` of
  {name}`NormedField.valuation`.
* {forward}`PadicComplexInt.isAdicComplete_span_p`,
  {forward}`PadicComplexInt.instIsIntegrallyClosed`,
  {forward}`PadicComplexInt.instIsAbsolutelyIntegrallyClosed`: $`{\mathcal{O}_{\mathbb{C}}}_p` is
  $`p`-adically complete, integrally closed, and absolutely integrally closed.
* {forward}`PadicComplex.residueFieldCharP`: the residue field of $`{\mathcal{O}_{\mathbb{C}}}_p`
  has characteristic $`p`.
* {forward}`PadicComplex.instIsLinearTopologyInt`, {forward}`PadicComplex.instCompleteSpaceInt`: the
  integers of $`\mathbb{C}_p` are complete and linearly topologized.
* {forward}`PadicComplex.integralCoefficientMap`: the continuous, injective inclusion
  (a ring homomorphism from $`\mathbb{Z}_p` to $`{\mathcal{O}_{\mathbb{C}}}_p`).
* {forward}`PadicComplex.isTopologicallyNilpotent_sub_one`: $`\zeta - 1` is topologically nilpotent
  if $`\zeta^p = 1`.
* {forward}`PadicComplex.norm_p`: $`\|p\| = p^{-1}` in $`\mathbb{C}_p`.
* {forward}`PadicComplex.norm_p_lt_one`, {forward}`PadicAlgCl.norm_p_lt_one`: $`\|p\| < 1` in
  $`\mathbb{C}_p` and in {name}`PadicAlgCl` $`p`.
* {forward}`PadicComplex.mem_range_coe_of_isIntegral`, {forward}`PadicComplex.mem_range_coe_algHom`:
  every element of $`\mathbb{C}_p` integral over $`\mathbb{Q}_p` (and in particular the image of any
  element algebraic over $`\mathbb{Q}_p` under a $`\mathbb{Q}_p`-algebra map into $`\mathbb{C}_p`)
  lies in the image of {name}`PadicAlgCl` $`p`.
* {forward}`PadicComplex.dense_setOf_isAlgebraic`: the algebraic numbers are dense in
  $`\mathbb{C}_p`.
* {forward}`PadicComplex.separableSpace`: $`\mathbb{C}_p` is a separable space.
* {forward}`PadicComplex.denselyNormedField`: the completed field $`\mathbb{C}_p` is densely normed.
* {forward}`PadicAlgCl.integerValuationSubring`: the ring of integers of {name}`PadicAlgCl` $`p` as
  a valuation subring, characterised by {forward}`PadicAlgCl.mem_integerValuationSubring` (norm at
  most $`1`) and {forward}`PadicAlgCl.mem_nonunits_integerValuationSubring` (nonunits: norm less
  than $`1`).

## References

* A. M. Robert, _A Course in p-adic Analysis_, Graduate Texts in Mathematics 198, Springer, 2000,
  Chapter 3, for the density of the algebraic numbers in $`\mathbb{C}_p` and the separability of
  $`\mathbb{C}_p`.
-/

public section

open scoped Topology

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- The real value of the valuation on $`\mathbb{C}_p` is its norm. -/
theorem valuation_coe (x : ℂ_[p]) : ((Valued.v x : NNReal) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm]
  simp [Valuation.norm_def, RankOne.hom_eq_embedding, Valuation.embedding_restrict]

variable {p} in
/-- An element of $`\mathbb{C}_p` lies in $`{\mathcal{O}_{\mathbb{C}}}_p` exactly when its norm is
at most $`1`. -/
@[simp]
theorem _root_.PadicComplexInt.mem_iff_norm_le_one {x : ℂ_[p]} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, valuation_coe,
    NNReal.coe_one]

/-- $`{\mathcal{O}_{\mathbb{C}}}_p` is the ring of integers of $`\mathbb{C}_p` for the valuation
induced by its norm. -/
theorem _root_.PadicComplexInt.integers_normedFieldValuation :
    (NormedField.valuation (K := ℂ_[p])).Integers 𝓞_ℂ_[p] :=
  have hmem (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ NormedField.valuation x ≤ 1 :=
    PadicComplexInt.mem_iff_norm_le_one.trans
      (Valued.integer.mem_iff.symm.trans (Valuation.mem_integer_iff _ _))
  { hom_inj := Subtype.val_injective
    map_le_one x := (hmem x).1 x.property
    exists_of_le_one {x} hx := ⟨⟨x, (hmem x).2 hx⟩, rfl⟩ }

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, the ring
-- to which statements about general nonarchimedean fields apply; without this it would be
-- `𝓞_ℂ_[p]` itself, the valuation ring of Mathlib's valuation `PadicComplex.valued`.
open scoped NormedField in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- The identity ring isomorphism from $`{\mathcal{O}_{\mathbb{C}}}_p` to the valuation ring
$`\mathcal{O}[\mathbb{C}_p]` of the norm valuation {name}`NormedField.valuation`; both are the
closed unit ball of $`\mathbb{C}_p`. Statements about the valuation ring of a general nonarchimedean
field reach $`{\mathcal{O}_{\mathbb{C}}}_p` along it. -/
noncomputable def _root_.PadicComplexInt.integerEquiv : 𝓞_ℂ_[p] ≃+* 𝒪[ℂ_[p]] :=
  (PadicComplexInt.integers_normedFieldValuation p).equivInteger

/-- {name}`PadicComplexInt.integerEquiv` is the identity on the underlying elements of
$`\mathbb{C}_p`. -/
@[simp]
theorem _root_.PadicComplexInt.coe_integerEquiv (a : 𝓞_ℂ_[p]) :
    ((PadicComplexInt.integerEquiv p a : 𝒪[ℂ_[p]]) : ℂ_[p]) = a :=
  (PadicComplexInt.integers_normedFieldValuation p).coe_equivInteger_apply a

end NormValuation

/-- The norm of {lean}`p` in $`\mathbb{C}_p` is $`p^{-1}`. -/
@[simp]
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

/-- $`\|p\| < 1` in $`\mathbb{C}_p`. -/
theorem norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)

-- These instances reuse the valued-integer proofs: the underlying subtypes are definitionally
-- equal, but typeclass search does not unfold `PadicComplexInt` to match their instance heads.
/-- The integers of $`\mathbb{C}_p` have a linear topology. -/
instance instIsLinearTopologyInt : IsLinearTopology 𝓞_ℂ_[p] 𝓞_ℂ_[p] :=
  inferInstanceAs (IsLinearTopology (Valued.integer ℂ_[p]) (Valued.integer ℂ_[p]))

/-- The integers of $`\mathbb{C}_p` are complete for the induced uniformity. -/
instance instCompleteSpaceInt : CompleteSpace 𝓞_ℂ_[p] :=
  inferInstanceAs (CompleteSpace (Valued.integer ℂ_[p]))

/-- $`{\mathcal{O}_{\mathbb{C}}}_p` is {lean}`p`-adically complete and separated. -/
instance _root_.PadicComplexInt.isAdicComplete_span_p :
    IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] :=
  (PadicComplexInt.integers_normedFieldValuation p).isAdicComplete_span_singleton
    (norm_p_lt_one p)

/-- $`{\mathcal{O}_{\mathbb{C}}}_p` is integrally closed. -/
instance _root_.PadicComplexInt.instIsIntegrallyClosed : IsIntegrallyClosed 𝓞_ℂ_[p] :=
  (PadicComplexInt.integers_normedFieldValuation p).isIntegrallyClosed

/-- $`{\mathcal{O}_{\mathbb{C}}}_p` is absolutely integrally closed. -/
instance _root_.PadicComplexInt.instIsAbsolutelyIntegrallyClosed :
    TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
  .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]

/-- The residue field of the integers of $`\mathbb{C}_p` has characteristic {lean}`p`. -/
instance residueFieldCharP : CharP (IsLocalRing.ResidueField 𝓞_ℂ_[p]) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
  rw [← map_natCast (IsLocalRing.residue 𝓞_ℂ_[p]), IsLocalRing.residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).2
  rw [← NNReal.coe_lt_coe, valuation_coe]
  exact norm_p_lt_one p

/-- The coefficient inclusion from the p-adic integers into the integers of $`\mathbb{C}_p`. -/
noncomputable def integralCoefficientMap : ℤ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun x ↦
    PadicComplexInt.mem_iff_norm_le_one.2 (by simpa using x.norm_le_one)

@[simp]
theorem integralCoefficientMap_coe (x : ℤ_[p]) :
    (integralCoefficientMap p x : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := (rfl)

/-- The integral coefficient inclusion is continuous for the induced p-adic topologies. -/
theorem continuous_integralCoefficientMap : Continuous (integralCoefficientMap p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p] |>.comp continuous_subtypeVal).subtype_mk _

/-- Extending integral coefficients to $`\mathbb{C}_p` loses no information. -/
theorem integralCoefficientMap_injective : Function.Injective (integralCoefficientMap p) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (congrArg Subtype.val h)

/-- The translated constant term of a {lean}`p`-th root of unity is topologically nilpotent. -/
theorem isTopologicallyNilpotent_sub_one (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) :
    IsTopologicallyNilpotent (ζ - 1) := by
  have hres : IsLocalRing.residue _ (ζ - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p)
    simp only [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, hζ, sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff (ζ - 1)).1 hres
  have hv := (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).1 hm
  have hn : ‖((ζ - 1 : 𝓞_ℂ_[p]) : ℂ_[p])‖ < 1 := by
    rw [← valuation_coe]
    exact_mod_cast hv
  exact tendsto_subtype_rng.mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)

variable {p} in
/-- Every element of $`\mathbb{C}_p` that is integral over $`\mathbb{Q}_p` lies in the image of
{lean}`PadicAlgCl p`. -/
theorem mem_range_coe_of_isIntegral {x : ℂ_[p]} (hx : IsIntegral ℚ_[p] x) :
    x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) := by
  obtain ⟨y, hy⟩ := hx.mem_range_algebraMap_of_minpoly_splits (K := PadicAlgCl p)
    (IsAlgClosed.splits _)
  exact ⟨y, by rwa [← PadicComplex.coe_eq] at hy⟩

variable {p} in
/-- The image of an element {lean}`r` algebraic over $`\mathbb{Q}_p` under any
$`\mathbb{Q}_p`-algebra homomorphism {lean}`(γ : R →ₐ[ℚ_[p]] ℂ_[p])`
lies in {lean}`PadicAlgCl p`. -/
theorem mem_range_coe_algHom {R : Type*} [Ring R] [Algebra ℚ_[p] R]
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) {r : R} (hr : IsAlgebraic ℚ_[p] r) :
    γ r ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) :=
  mem_range_coe_of_isIntegral (hr.isIntegral.map γ)

variable {p} in
/-- Any {lean}`k`-th root ($`k \ne 0`) in $`\mathbb{C}_p` of an element of {lean}`PadicAlgCl p`
already lies in {lean}`PadicAlgCl p`. -/
theorem exists_coe_eq_of_pow_eq_coe {k : ℕ} (hk : k ≠ 0) {a : PadicAlgCl p} {y : ℂ_[p]}
    (hy : y ^ k = ((a : PadicAlgCl p) : ℂ_[p])) :
    ∃ x : PadicAlgCl p, x ^ k = a ∧ ((x : PadicAlgCl p) : ℂ_[p]) = y := by
  obtain ⟨P, hP_mon, hP_root⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map
      (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
  obtain ⟨x, hx⟩ := mem_range_coe_of_isIntegral (p := p) (x := y)
    ⟨P.comp (Polynomial.X ^ k), hP_mon.comp (Polynomial.monic_X_pow k) (by simp [hk]), by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hy]; exact hP_root⟩
  have hpow_coe : ((x ^ k : PadicAlgCl p) : ℂ_[p]) = ((x : PadicAlgCl p) : ℂ_[p]) ^ k :=
    map_pow (algebraMap (PadicAlgCl p) ℂ_[p]) x k
  exact ⟨x, UniformSpace.Completion.coe_inj.mp (hpow_coe.trans (hx.symm ▸ hy)), hx⟩

/-- *The algebraic numbers are dense in $`\mathbb{C}_p`.* -/
theorem dense_setOf_isAlgebraic : Dense {x : ℂ_[p] | IsAlgebraic ℚ x} := by
  have hℚ : DenseRange (algebraMap ℚ ℚ_[p]) := by
    rw [show ⇑(algebraMap ℚ ℚ_[p]) = Rat.cast from funext (eq_ratCast _)]
    exact Padic.denseRange_ratCast p
  refine dense_closure.mp <|
    Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))
  rintro _ ⟨x, rfl⟩
  rw [coe_eq]
  exact ((Algebra.IsAlgebraic.isAlgebraic x).algebraMap (A := ℂ_[p])).mem_closure_setOf_isAlgebraic
    hℚ

/-- *$`\mathbb{C}_p` is separable*: the countable set of algebraic numbers is dense. -/
instance separableSpace : TopologicalSpace.SeparableSpace ℂ_[p] :=
  ⟨⟨_, Algebraic.countable ℚ ℂ_[p], dense_setOf_isAlgebraic p⟩⟩

/-- *$`\mathbb{C}_p` is densely normed*: as an algebraically closed nontrivially normed field, its
positive norms are dense in $`(0, \infty)`. -/
noncomputable instance denselyNormedField : DenselyNormedField ℂ_[p] where
  -- `by` enters a private proof context, keeping `Analysis.Normed.Field.Basic` a private import
  lt_norm_lt _ _ := by exact NormedField.exists_lt_norm_lt_of_isAlgClosed ℂ_[p]

-- Ensure that `DenselyNormedField` induces the existing normed and nontrivially normed field
-- instances on `ℂ_[p]`.
example : (inferInstance : NormedField ℂ_[p]) = PadicComplex.normedField p := by
  with_reducible_and_instances rfl

example :
    (inferInstance : NontriviallyNormedField ℂ_[p]) = PadicComplex.nontriviallyNormedField p := by
  with_reducible_and_instances rfl

end PadicComplex

namespace PadicAlgCl

variable (p : ℕ) [Fact p.Prime]

/-- $`\|p\| < 1` in {lean}`PadicAlgCl p`. -/
theorem norm_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicComplex.norm_extends, PadicComplex.coe_natCast]
  exact PadicComplex.norm_p_lt_one p

/-- The ring of integers of {lean}`PadicAlgCl p`, as a valuation subring: the elements of norm at
most $`1` for the {lean}`p`-adic valuation. -/
noncomputable def integerValuationSubring : ValuationSubring (PadicAlgCl p) :=
  Valued.v.valuationSubring

variable {p}

/-- An element of {lean}`PadicAlgCl p` lies in its ring of integers exactly when its norm is at
most $`1`. -/
@[simp]
theorem mem_integerValuationSubring {x : PadicAlgCl p} :
    x ∈ integerValuationSubring p ↔ ‖x‖ ≤ 1 := by
  rw [integerValuationSubring, Valuation.mem_valuationSubring_iff, ← Valuation.mem_integer_iff]
  exact Valued.integer.mem_iff

/-- An element of {lean}`PadicAlgCl p` is a nonunit of its ring of integers exactly when its norm
is less than $`1`. -/
@[simp]
theorem mem_nonunits_integerValuationSubring {x : PadicAlgCl p} :
    x ∈ (integerValuationSubring p).nonunits ↔ ‖x‖ < 1 := by
  rw [integerValuationSubring, ValuationSubring.mem_nonunits_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

/-- The ring of integers of {lean}`PadicAlgCl p` is the ring of integers of its valued-field
valuation. -/
theorem integers_integerValuationSubring :
    Valuation.Integers (Valued.v : Valuation (PadicAlgCl p) _)
      (integerValuationSubring p).toSubring :=
  Valuation.integer.integers _

/-- The integer valuation subring of {lean}`PadicAlgCl p` equals the valuation subring of
{name}`NormedField.valuation`. -/
theorem integerValuationSubring_eq_normedField_valuationSubring :
    integerValuationSubring p =
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := by
  ext x
  simp only [mem_integerValuationSubring, Valuation.mem_valuationSubring_iff,
    NormedField.valuation_apply]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

end PadicAlgCl
