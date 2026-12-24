/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.LinearAlgebra.Dimension.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# The order filtration of a function field at a place

A place $`P` of $`F / k` filters $`F` by the order of vanishing at $`P`: for an integer $`a`, zero
together with the nonzero functions satisfying $`\operatorname{ord}_P z \ge a` forms the
$`k`-subspace

$`\mathfrak{m}_P^a = \{z \in F \mid v_P z \le \exp(-a)\}`

of $`F`, decreasing in $`a`. At $`a = 0` its membership condition is $`v_P z \le 1`, that of the
valuation ring $`\mathcal{O}_P`, and at $`a = 1` it is $`v_P z < 1`, that of the maximal ideal
$`\mathfrak{m}_P` of $`\mathcal{O}_P`. For negative $`a` it is the fractional ideal of functions
with a pole of order at most $`-a`, so the whole filtration lives inside $`F` and no completion is
taken.

This file constructs that filtration and computes its successive quotients. Multiplication by a
function of order $`-a` identifies $`\mathfrak{m}_P^a / \mathfrak{m}_P^{a + 1}` with the residue
field $`F_P` ({forward}`TauCeti.Place.filtrationQuotientEquivResidueField`), and iterating this
along the tower gives the dimension formula

$`\dim_k (\mathfrak{m}_P^a / \mathfrak{m}_P^b) = (b - a) \cdot \deg P`  for  $`a \le b`

({forward}`TauCeti.Place.finrank_quotient_filtration`). This is the local half of the
local-to-global engine of Stichtenoth's Section I.5: the global half identifies the quotient
$`A_F(E) / A_F(D)` of two members of the divisor filtration of the repartition space with a finite
direct sum of these local quotients, and so computes $`\dim_k (A_F(E) / A_F(D)) = \deg E - \deg D`.

## Main definitions

* {forward}`TauCeti.Place.filtration`: the subspace $`\mathfrak{m}_P^a \subseteq F`.
* {forward}`TauCeti.Place.filtrationResidue`: for $`s` of order $`-a`, the $`k`-linear evaluation
  $`\mathfrak{m}_P^a \to F_P`, $`z \mapsto (s \cdot z)(P)`.
* {forward}`TauCeti.Place.filtrationQuotientEquivResidueField`: the induced isomorphism
  $`\mathfrak{m}_P^a / \mathfrak{m}_P^{a + 1} \simeq_k F_P`.

## Main results

* {forward}`TauCeti.Place.rank_quotient_filtration_add_one`: one step of the filtration has the rank
  of the residue field.
* {forward}`TauCeti.Place.mem_maximalIdeal_pow_iff_coe_mem_filtration`: the positive part of the
  place filtration is the maximal-ideal filtration of the valuation ring.
* {forward}`TauCeti.Place.finrank_quotient_filtration_add` and
  {forward}`TauCeti.Place.finrank_quotient_filtration`:
  $`\dim_k (\mathfrak{m}_P^a / \mathfrak{m}_P^b) = (b - a) \cdot \deg P`, in the form indexed by
  $`b = a + n` with $`n : \mathbb{N}` and in the integer form.
* {forward}`TauCeti.Place.finiteDimensional_quotient_filtration`: those quotients are
  finite-dimensional as soon as the residue field is, which for a function field is
  {name (scope := "TauCeti.FieldTheory.FunctionField.Place.Degree")}`TauCeti.Place.finiteDimensional_residueField`.
* {forward}`TauCeti.Place.apply_mem_filtration_equivOfRingEquiv_iff`: a semilinear field isomorphism
  identifies the order filtrations at a place and at its transport.

## Implementation notes

Membership is stated multiplicatively, as $`v_P z \le \exp (-a)`, and not in the unguarded additive
form $`\operatorname{ord}_P z \ge a`, which the junk value $`\operatorname{ord}_P 0 = 0` would get
wrong at $`a > 0`: the additive carrier would not contain $`0` at positive $`a` and so would not be
a subspace. This is the convention of
{name (scope := "TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic")}`TauCeti.riemannRochSpace`
and
{name (scope := "TauCeti.FieldTheory.FunctionField.Repartition.Basic")}`TauCeti.adeleFiltration`, of
which this filtration is the one-place shadow; {forward}`TauCeti.Place.mem_filtration_iff_le_ord` is
the additive form, guarded by $`z \ne 0`.

The relative quotients are spelled $`\mathfrak{m}_P^a / \mathfrak{m}_P^b`, the quotient of
{forward}`TauCeti.Place.filtration` at $`a` by the {name}`Submodule.submoduleOf` trace of the
filtration at $`b`, using Mathlib's {name}`Submodule.submoduleOf` for the trace of the smaller
subspace on the larger one. The dimension formula is proved first as a statement about
{name}`Module.rank`, where it needs no finiteness hypothesis at all, and then transported to
{name}`Module.finrank` through {name}`Cardinal.toNat_mul`; it therefore holds unconditionally, both
sides being zero when the residue field is infinite-dimensional over $`k`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Sections I.1 and I.5.
-/

public section

open scoped WithZero

namespace TauCeti

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The filtration -/

/-- The subspace $`\mathfrak{m}_P^a` whose nonzero elements are the functions satisfying
$`\operatorname{ord}_P z \ge a` at {lean}`P`, for {lean}`a` an arbitrary integer: for $`a \le 0` it
is the space of functions with a pole of order at most $`-a` at {lean}`P`, and for $`a > 0` the
{lean}`a`-th power of the maximal ideal of $`\mathcal{O}_P`.

The defining condition is the multiplicative $`v_P z \le \exp (-a)`, which is junk-free at $`z = 0`;
{forward}`TauCeti.Place.mem_filtration_iff_le_ord` is the additive form. -/
noncomputable def filtration (P : Place k F) (a : ℤ) : Submodule k F :=
  letI : Algebra k P.valuation.integer :=
    ((algebraMap k F).codRestrict P.valuation.integer
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation)).toAlgebra
  letI : IsScalarTower k P.valuation.integer F := .of_algebraMap_eq fun _ ↦ rfl
  (P.valuation.leSubmodule (WithZero.exp (-a))).restrictScalars k

variable (P : Place k F)

/-- Membership in $`\mathfrak{m}_P^a`, unfolded. -/
@[simp]
theorem mem_filtration_iff {a : ℤ} {z : F} :
    z ∈ P.filtration a ↔ P.valuation z ≤ WithZero.exp (-a) :=
  (Iff.rfl)

/-- The additive form of membership in $`\mathfrak{m}_P^a`. The nonvanishing hypothesis guards the
junk value $`\operatorname{ord}_P 0 = 0`: the zero function lies in $`\mathfrak{m}_P^a` for every
{lean}`a`, whereas the inequality $`a \le \operatorname{ord}_P 0` fails precisely when $`a > 0`. -/
theorem mem_filtration_iff_le_ord {a : ℤ} {z : F} (hz : z ≠ 0) :
    z ∈ P.filtration a ↔ a ≤ P.ord z := by
  rw [mem_filtration_iff, P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp]
  omega

/-- $`\mathfrak{m}_P^0` is the valuation ring of {lean}`P`. -/
theorem mem_filtration_zero_iff {z : F} : z ∈ P.filtration 0 ↔ z ∈ P.integers := by
  simp [mem_integers_iff]

/-- Membership in $`\mathfrak{m}_P^1` is the maximal-ideal condition $`v_P z < 1`
({name}`TauCeti.Place.mem_maximalIdeal_iff_valuation_lt_one`): $`\mathfrak{m}_P^1` is the maximal
ideal of $`\mathcal{O}_P`, seen inside {lean}`F`. -/
theorem mem_filtration_one_iff {z : F} : z ∈ P.filtration 1 ↔ P.valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [P.mem_filtration_iff_le_ord hz, P.valuation_lt_one_iff_ord_pos hz]
    omega

/-- The positive part of the order filtration is the maximal-ideal filtration of the valuation ring:
an integral function belongs to $`\mathfrak{m}_P^n` exactly when its image in the function field
lies in {lean}`P.filtration n`, that is, when $`v_P(x) \le \exp (-n)`. -/
@[simp]
theorem mem_maximalIdeal_pow_iff_coe_mem_filtration (n : ℕ) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔ (x : F) ∈ P.filtration n := by
  have hint : P.valuation.Integers P.integers :=
    P.integers_def ▸ Valuation.valuationSubring.integers P.valuation
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible P.integers
  let e : P.integers ≃+* P.valuation.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring P.integers_def)
  have heπirr : Irreducible (e π) := hπirr.map e
  have hπuni : P.valuation.IsUniformizer (e π : F) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span P.valuation heπirr.maximalIdeal_eq
  have heπ : ((e π : P.valuation.valuationSubring) : F) = (π : F) :=
    RingEquiv.coe_subringCongr_apply _ π
  have hπ : P.valuation (algebraMap P.integers F π) = WithZero.exp (-1 : ℤ) := by
    rw [ValuationSubring.algebraMap_apply, ← heπ]
    simpa [Valuation.IsUniformizer.iff, P.generator_eq_exp_neg_one] using hπuni
  have hpow : x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔
      P.valuation (algebraMap P.integers F x) ≤
        P.valuation (algebraMap P.integers F π) ^ n :=
    Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπirr n) x
  rw [hpow, P.mem_filtration_iff, ValuationSubring.algebraMap_apply]
  simp only [hπ, ← WithZero.exp_nsmul]
  norm_num

/-- Two functions integral at {lean}`P` have the same value at {lean}`P` exactly when they differ by
a function of positive order: $`\mathfrak{m}_P^1` is the maximal ideal of $`\mathcal{O}_P`, seen
inside {lean}`F`. -/
theorem residue_eq_iff_sub_mem_filtration_one {y z : P.integers} :
    IsLocalRing.residue P.integers y = IsLocalRing.residue P.integers z ↔
      (y : F) - (z : F) ∈ P.filtration 1 := by
  -- Expose subtraction in the valuation subring as subtraction in its fraction field.
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_valuation_lt_one, ← mem_filtration_one_iff,
    show ((y - z : P.integers) : F) = (y : F) - (z : F) from rfl]

/-- The filtration decreases: vanishing to higher order is a stronger condition. -/
theorem filtration_antitone : Antitone P.filtration := fun a b hab z hz ↦
  P.mem_filtration_iff.mpr
    ((P.mem_filtration_iff.mp hz).trans (WithZero.exp_le_exp.mpr (by omega)))

/-- A function congruent modulo the {lean}`m`-th filtration to a regular function is regular. -/
theorem mem_integers_of_sub_mem_filtration {y w : F} (hy : y ∈ P.integers) {m : ℕ}
    (hw : w - y ∈ P.filtration m) : w ∈ P.integers := by
  have := add_mem (P.filtration_antitone (Nat.cast_nonneg m) hw)
    (P.mem_filtration_zero_iff.mpr hy)
  rwa [sub_add_cancel, mem_filtration_zero_iff] at this

/-- A function of order at least {lean}`a` and one of order at least {lean}`b` have a product of
order at least $`a + b`. -/
theorem mul_mem_filtration {a b : ℤ} {z w : F} (hz : z ∈ P.filtration a)
    (hw : w ∈ P.filtration b) : z * w ∈ P.filtration (a + b) := by
  rw [mem_filtration_iff, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' (P.mem_filtration_iff.mp hz) (P.mem_filtration_iff.mp hw)

/-- A finite product of functions of orders at least $`a(i)` has order at least $`\sum a(i)`. -/
theorem prod_mem_filtration {ι : Type*} (s : Finset ι) {a : ι → ℤ} {z : ι → F}
    (hz : ∀ i ∈ s, z i ∈ P.filtration (a i)) : ∏ i ∈ s, z i ∈ P.filtration (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact P.mul_mem_filtration (hz j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))

/-- A function integral at {lean}`P` and congruent to $`1` to order {lean}`a` stays congruent to
$`1` to order {lean}`a` after being raised to a power. -/
theorem pow_sub_one_mem_filtration {a : ℤ} {u : F} (hu : u ∈ P.integers)
    (h : u - 1 ∈ P.filtration a) (n : ℕ) : u ^ n - 1 ∈ P.filtration a := by
  induction n with
  | zero =>
    rw [pow_zero, sub_self]
    exact Submodule.zero_mem (P.filtration a)
  | succ n ih =>
    -- Split the successor power difference into the induction term and `u - 1`.
    rw [show u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) by ring]
    refine Submodule.add_mem _ ?_ h
    simpa using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr hu) ih

/-- A function lies in the step of the filtration cut out by its own order.  At $`z = 0` this
reads $`0 \in \mathfrak{m}_P^0`, the junk value $`\operatorname{ord}_P 0 = 0` doing no harm. -/
theorem mem_filtration_ord (z : F) : z ∈ P.filtration (P.ord z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (P.mem_filtration_iff_le_ord hz).mpr le_rfl

/-- A finite sum of terms $`c(d) \cdot t^d` with every $`d` at least {lean}`n` lies in the
{lean}`n`-th filtration step when {lean}`t` is a uniformizer. -/
theorem sum_algebraMap_mul_pow_mem_filtration {t : F} (ht : P.ord t = 1) {n : ℕ} (c : ℕ → k)
    (S : Finset ℕ) (hS : ∀ d ∈ S, n ≤ d) :
    ∑ d ∈ S, algebraMap k F (c d) * t ^ d ∈ P.filtration n := by
  apply Submodule.sum_mem
  intro d hd
  have hpow := P.mem_filtration_ord (t ^ d)
  simp only [P.ord_pow, ht, mul_one] at hpow
  have hdegree : (n : ℤ) ≤ (d : ℤ) := by exact_mod_cast hS d hd
  apply P.filtration_antitone hdegree
  have hm := P.mul_mem_filtration
    (P.mem_filtration_zero_iff.mpr (P.algebraMap_mem_integers (c d))) hpow
  simpa only [zero_add] using hm

/-! ### The successive quotients -/

section Residue

variable {P} {a : ℤ} {s : F}

/-- Multiplying a function of order at least {lean}`a` by one of order $`-a` lands in the valuation
ring: the integrality behind the evaluation map {forward}`TauCeti.Place.filtrationResidue`. -/
theorem mul_mem_integers_of_mem_filtration (hs : P.ord s = -a) {z : F}
    (hz : z ∈ P.filtration a) : s * z ∈ P.integers := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hs0 hz0, hs]
  have := (P.mem_filtration_iff_le_ord hz0).mp hz
  omega

/-- Evaluation of $`s \cdot z` at {lean}`P`, for a fixed function {lean}`s` of order $`-a`: a
{lean}`k`-linear map from $`\mathfrak{m}_P^a` to the residue field $`F_P`, whose kernel is
$`\mathfrak{m}_P^{a + 1}` and which is surjective. It is the local form of the evaluation map in
Stichtenoth's proof of Lemma 1.4.8.

Defining the map needs nothing beyond {lean}`hs`; it is only its kernel and its surjectivity
({forward}`TauCeti.Place.ker_filtrationResidue`,
{forward}`TauCeti.Place.filtrationResidue_surjective`) that fail at $`s = 0`, so those carry the
nonvanishing hypothesis. -/
noncomputable def filtrationResidue (hs : P.ord s = -a) :
    P.filtration a →ₗ[k] P.ResidueField where
  toFun z := P.eval ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩
  map_add' z w := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (by push_cast; ring))
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (by push_cast [Algebra.smul_def]; ring))

@[simp]
theorem filtrationResidue_apply (hs : P.ord s = -a) (z : P.filtration a) :
    filtrationResidue hs z =
      IsLocalRing.residue P.integers
        ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩ :=
  P.eval_apply _

/-- The evaluation $`z \mapsto (s \cdot z)(P)` vanishes exactly on the next step of the filtration.
-/
theorem filtrationResidue_eq_zero_iff (hs : P.ord s = -a) (hs0 : s ≠ 0) (z : P.filtration a) :
    filtrationResidue hs z = 0 ↔ (z : F) ∈ P.filtration (a + 1) := by
  rw [filtrationResidue_apply]
  rcases eq_or_ne (z : F) 0 with hz0 | hz0
  · have h0 : (⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩ : P.integers) = 0 :=
      Subtype.ext (by simp [hz0])
    rw [h0, map_zero, hz0]
    simp
  · rw [P.residue_eq_zero_iff_ord_pos (mul_ne_zero hs0 hz0), P.ord_mul hs0 hz0, hs,
      P.mem_filtration_iff_le_ord hz0]
    omega

/-- The evaluation $`z \mapsto (s \cdot z)(P)` kills exactly the next step of the filtration. -/
theorem ker_filtrationResidue (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    LinearMap.ker (filtrationResidue hs) =
      (P.filtration (a + 1)).submoduleOf (P.filtration a) := by
  have hmem : ∀ w : P.filtration a,
      w ∈ (P.filtration (a + 1)).submoduleOf (P.filtration a) ↔ (w : F) ∈ P.filtration (a + 1) :=
    fun _ ↦ Submodule.mem_comap
  ext z
  rw [LinearMap.mem_ker, hmem, filtrationResidue_eq_zero_iff hs hs0]

/-- Every residue is attained: $`z \mapsto (s \cdot z)(P)` maps $`\mathfrak{m}_P^a` onto the residue
field. -/
theorem filtrationResidue_surjective (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    Function.Surjective (filtrationResidue hs) := by
  intro ξ
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective (R := P.integers) ξ
  have hu : s⁻¹ * (u : F) ∈ P.filtration a := by
    rcases eq_or_ne (u : F) 0 with hu0 | hu0
    · simp [hu0]
    · rw [P.mem_filtration_iff_le_ord (mul_ne_zero (inv_ne_zero hs0) hu0),
        P.ord_mul (inv_ne_zero hs0) hu0, P.ord_inv, hs]
      have := P.mem_integers_iff_ord_nonneg.mp u.property
      omega
  refine ⟨⟨s⁻¹ * (u : F), hu⟩, ?_⟩
  rw [filtrationResidue_apply]
  exact congrArg _ (Subtype.ext (by field_simp))

/-- *The local quotient of the order filtration.* Multiplication by a function {lean}`s` of order
$`-a`, followed by evaluation at {lean}`P`, identifies $`\mathfrak{m}_P^a / \mathfrak{m}_P^{a + 1}`
with the residue field $`F_P` as {lean}`k`-vector spaces. -/
noncomputable def filtrationQuotientEquivResidueField (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) ≃ₗ[k]
      P.ResidueField :=
  (Submodule.quotEquivOfEq _ _ (ker_filtrationResidue hs hs0).symm).trans
    ((filtrationResidue hs).quotKerEquivOfSurjective (filtrationResidue_surjective hs hs0))

/-- The quotient equivalence evaluates the residue of $`s \cdot z` on a representative {lean}`z`. -/
@[simp]
theorem filtrationQuotientEquivResidueField_apply_mk (hs : P.ord s = -a) (hs0 : s ≠ 0)
    (z : P.filtration a) :
    filtrationQuotientEquivResidueField hs hs0 (Submodule.Quotient.mk z) =
      IsLocalRing.residue P.integers ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩
          := by
  simp [filtrationQuotientEquivResidueField]

end Residue

/-- One step of the order filtration has the rank of the residue field. -/
theorem rank_quotient_filtration_add_one (a : ℤ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) =
      Module.rank k P.ResidueField := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq (-a)
  exact (filtrationQuotientEquivResidueField hs hs0).rank_eq

/-- Transport of a relative rank along an equality of indices, which lets the induction below
step from $`a + (n + 1 : \mathbb{N})` to $`(a + n) + 1` without rewriting inside a quotient type. -/
private lemma rank_quotient_filtration_congr (P : Place k F) {a b b' : ℤ} (h : b = b') :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) =
      Module.rank k (↥(P.filtration a) ⧸ (P.filtration b').submoduleOf (P.filtration a)) := by
  subst h
  rfl

/-- *The dimension of a local quotient of the order filtration*, in the form indexed by a natural
number of steps: $`\dim_k (\mathfrak{m}_P^a / \mathfrak{m}_P^{a + n}) = n \cdot \deg P`, at the
level of ranks and so without any finiteness hypothesis on the residue field. -/
theorem rank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * Module.rank k P.ResidueField := by
  induction n with
  | zero =>
    have : (P.filtration a).submoduleOf (P.filtration a) = ⊤ := Submodule.submoduleOf_self _
    simp [this]
  | succ n ih =>
    have hcast : a + ((n + 1 : ℕ) : ℤ) = a + n + 1 := by push_cast; ring
    have hpq : P.filtration (a + n + 1) ≤ P.filtration (a + n) := P.filtration_antitone (by omega)
    have hqr : P.filtration (a + n) ≤ P.filtration a := P.filtration_antitone (by omega)
    rw [rank_quotient_filtration_congr P hcast, rank_quotient_submoduleOf_tower hpq hqr,
      rank_quotient_filtration_add_one, ih]
    push_cast
    ring

/-- *The dimension of a local quotient of the order filtration* (Stichtenoth, Section I.5): the
{lean}`k`-dimension of $`\mathfrak{m}_P^a / \mathfrak{m}_P^{a + n}` is $`n \cdot \deg P`.

Both sides are junk — zero — when the residue field is infinite-dimensional over {lean}`k`, so no
finiteness hypothesis is needed; for a function field the residue field is always finite-dimensional
({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Degree")}`TauCeti.Place.finiteDimensional_residueField`).
-/
theorem finrank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.finrank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * P.degree := by
  rw [Module.finrank, rank_quotient_filtration_add, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    degree_eq_finrank, Module.finrank]

/-- *The dimension of a local quotient of the order filtration*, in integer form: for $`a \le b`,
$`\dim_k (\mathfrak{m}_P^a / \mathfrak{m}_P^b) = (b - a) \cdot \deg P`. This is the local input of
the local-to-global engine computing $`\dim_k (A_F(E) / A_F(D)) = \deg E - \deg D` for the divisor
filtration of the repartition space. -/
theorem finrank_quotient_filtration {a b : ℤ} (hab : a ≤ b) :
    (Module.finrank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) : ℤ) =
      (b - a) * P.degree := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [finrank_quotient_filtration_add]
  push_cast
  ring

/-- The local quotients of the order filtration are finite-dimensional as soon as the residue field
is, which for a function field is
{name (scope := "TauCeti.FieldTheory.FunctionField.Place.Degree")}`TauCeti.Place.finiteDimensional_residueField`.
No order relation between {lean}`a` and {lean}`b` is needed: for $`b \le a` the quotient is trivial.
-/
theorem finiteDimensional_quotient_filtration [Module.Finite k P.ResidueField] (a b : ℤ) :
    FiniteDimensional k
      (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [rank_quotient_filtration_add]
    exact Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0
      (Module.rank_lt_aleph0_iff.mpr ‹Module.Finite k P.ResidueField›)
  · have : (P.filtration b).submoduleOf (P.filtration a) = ⊤ :=
      Submodule.submoduleOf_eq_top.mpr (P.filtration_antitone hab.le)
    rw [this]
    infer_instance

/-! ### Transport along semilinear isomorphisms -/

section Equiv

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))

/-- A semilinear field isomorphism identifies the order filtrations at a place and at its
transport. -/
theorem apply_mem_filtration_equivOfRingEquiv_iff {m : ℤ} {z : F} :
    τ z ∈ (equivOfRingEquiv σ τ h P).filtration m ↔ z ∈ P.filtration m := by
  simp only [mem_filtration_iff, valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply]

end Equiv

end Place

end TauCeti
