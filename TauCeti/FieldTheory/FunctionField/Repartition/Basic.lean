/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Repartitions of an algebraic function field

A *repartition* (Chevalley's name; Stichtenoth says _adele_) of an algebraic function field $`F / k`
is a family $`a : \operatorname{Place}(k, F) \to F` of elements of $`F` itself — no completions are
taken — that is integral at all but finitely many places. They form the repartition space

$`A_F = \{a : \operatorname{Place}(k, F) \to F \mid \forall^{\mathrm{f}} P \text{ in cofinite},\ v_P(a(P)) \le 1\}`,

filtered by the subspaces

$`A_F(D) = \{a : \operatorname{Place}(k, F) \to F \mid \forall P,\ v_P(a(P)) \le \exp(D(P))\}`

attached to the divisors $`D` of $`F / k`.  This file constructs both, embeds $`F` diagonally,
and proves the basic calculus of the filtration: it is monotone and directed, it exhausts
$`A_F`, and it cuts the diagonal copy of $`F` in exactly the Riemann–Roch space $`L(D)`.

It is Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., Definitions 1.5.2 and 1.5.3,
together with the elementary lemmas that Section I.5 uses without numbering them, and the
repartitions $`\iota_P x` supported at a single place from his Definition 1.7.1.  The
quotients $`A_F(E)/A_F(D)` and $`A_F / (A_F(D) + F)`, the index of specialty, and Weil
differentials are the work that consumes this file.

## Main definitions

* {forward}`TauCeti.repartitionSpace`: the repartition space $`A_F` (Definition 1.5.2), as a
  $`k`-subspace of $`\operatorname{Place}(k, F) \to F`.
* {forward}`TauCeti.adeleFiltration`: the subspace $`A_F(D)` attached to a divisor (Definition
  1.5.3).
* {forward}`TauCeti.diagonalRepartitions`: the diagonal copy of $`F` inside
  $`\operatorname{Place}(k, F) \to F`, the image of {name}`Pi.constAlgHom`.
* {forward}`TauCeti.submoduleOfAdeleFiltrationSupDiagonalRepartitions`: the subspace
  $`(A_F(D) + F) \cap A_F` of $`A_F`, whose cokernel computes the index of specialty.
* {forward}`TauCeti.repartitionMul`: multiplication of a repartition by a function, as a
  $`k`-algebra map to the $`k`-linear endomorphisms of $`A_F`.
* {forward}`TauCeti.singleRepartition`: the repartition $`\iota_P x` carrying the entry $`x` at a
  single place $`P`, as a $`k`-linear map from $`F` to $`A_F`.

## Main results

* {forward}`TauCeti.mem_repartitionSpace_iff_finite` and {forward}`TauCeti.mem_adeleFiltration_iff`:
  the two membership conditions, cofinite integrality and the pointwise bound.
* {forward}`TauCeti.adeleFiltration_le_repartitionSpace`, {forward}`TauCeti.adeleFiltration_mono`
  and {forward}`TauCeti.directed_adeleFiltration`: the filtration lands in $`A_F`, and is monotone
  and directed.
* {forward}`TauCeti.adeleFiltration_sup`: $`A_F(D \sqcup E) = A_F(D) + A_F(E)`, the place-by-place
  splitting.
* {forward}`TauCeti.repartitionSpace_eq_iSup` and {forward}`TauCeti.coe_repartitionSpace_eq_iUnion`:
  $`A_F = \bigcup_D A_F(D)`, the exhaustion.
* {forward}`TauCeti.diagonalRepartitions_le_repartitionSpace`: the diagonal
  $`F \hookrightarrow A_F`, which is where the finiteness of the zeros and poles of a function
  enters.
* {forward}`TauCeti.diagonalRepartitions_inf_adeleFiltration`: $`F \cap A_F(D) = L(D)`, the lemma
  that ties the filtration to the Riemann–Roch spaces, and its relative form
  {forward}`TauCeti.adeleFiltration_inf_sup_diagonalRepartitions`:
  $`A_F(E) \cap (A_F(D) + F) = A_F(D) + L(E)` for $`D \le E`.
* {forward}`TauCeti.smul_mem_adeleFiltration_iff` and
  {forward}`TauCeti.smul_mem_adeleFiltration_sub_principal`: multiplying by a function $`z`
  translates the filtration by $`\operatorname{div}(z)`, exactly as it does for Riemann–Roch spaces.
* {forward}`TauCeti.smul_mem_repartitionSpace` and {forward}`TauCeti.smul_mem_diagonalRepartitions`:
  both $`A_F` and the diagonal are stable under multiplication by a function.
* {forward}`TauCeti.singleRepartition_mem_adeleFiltration_iff`: the bound defining $`A_F(D)` is a
  condition at the single place $`P` on the repartitions supported there.

## Implementation notes

Both membership conditions are stated *multiplicatively*, as $`v_P(a(P)) \le \exp(D(P))`, and never
in the additive form $`\operatorname{ord}_P(a(P)) \ge -D(P)`. The additive form is wrong as written:
the junk value $`\operatorname{ord}_P 0 = 0` would throw the zero entries out of $`A_F(D)` at every
place where $`D(P) < 0`, so the additive carrier is not even closed under addition. With the
multiplicative condition, $`v_P(0) = 0 \le \exp(D(P))` holds at every place, so $`A_F(D)` contains
$`0` definitionally. This is the same convention as {name}`TauCeti.riemannRochSpace`, entrywise,
which is what makes {forward}`TauCeti.diagonalRepartitions_inf_adeleFiltration` hold on the nose.

$`A_F` is pinned as a {forward_lean}`Submodule k`, because a Weil differential is by definition a
$`k`-linear form on it. Its multiplicative structure is not lost:
{forward}`TauCeti.one_mem_repartitionSpace` and {forward}`TauCeti.mul_mem_repartitionSpace` record
that it is a subring, and {forward}`TauCeti.smul_mem_repartitionSpace` records the $`F`-scalar
multiplication that the $`F`-vector space structure on the Weil differentials is built from.

$`\iota_P x` is built from {name}`Finsupp.lsingle` at $`P`, not from {name}`Pi.single` or
{name}`LinearMap.single`: the latter two carry a {name}`DecidableEq` argument, and no instance
supplies a decidable equality of places, while {name}`Finsupp.single` needs none.
{forward}`TauCeti.singleRepartition_self` and {forward}`TauCeti.singleRepartition_of_ne` determine
$`\iota_P x` entrywise, so nothing downstream has to mention {name}`Finsupp`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section I.5 and Definition 1.7.1.
-/

public section

open scoped WithZero

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The repartition space -/

variable (k F) in
/-- The *repartition space* $`A_F` of $`F / k` (Stichtenoth, Definition 1.5.2): the families
$`a : \operatorname{Place}(k, F) \to F` whose entries lie in {lean}`F` itself — no completions — and
are integral at all but finitely many places.

The integrality condition is the multiplicative $`v_P(a(P)) \le 1`, which is junk-free at zero
entries, and the "all but finitely many" is {name}`Filter.cofinite`; the equivalent
finite-exceptional- set form is {forward}`TauCeti.mem_repartitionSpace_iff_finite`. -/
noncomputable def repartitionSpace : Submodule k (Place k F → F) where
  carrier := {a : Place k F → F | ∀ᶠ (P : Place k F) in Filter.cofinite, P.valuation (a P) ≤ 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact (ha.and hb).mono fun P h ↦
      (P.valuation.map_add (a P) (b P)).trans (max_le h.1 h.2)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Filter.Eventually.of_forall fun P ↦ by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases eq_or_ne c 0 with rfl | hc
    · exact Filter.Eventually.of_forall fun P ↦ by simp
    · refine ha.mono fun P h ↦ ?_
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
      exact h

/-- Membership in $`A_F`, unfolded: the entries are integral at cofinitely many places. -/
@[simp]
theorem mem_repartitionSpace_iff {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ ∀ᶠ (P : Place k F) in Filter.cofinite, P.valuation (a P) ≤ 1 :=
  (Iff.rfl)

/-- Membership in $`A_F` in terms of the finite exceptional set. -/
theorem mem_repartitionSpace_iff_finite {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ {P : Place k F | ¬ P.valuation (a P) ≤ 1}.Finite :=
  mem_repartitionSpace_iff.trans Filter.eventually_cofinite

/-- Membership in $`A_F` in terms of the valuation rings: the entries lie in the local ring at
all but finitely many places. -/
theorem mem_repartitionSpace_iff_integers {a : Place k F → F} :
    a ∈ repartitionSpace k F ↔ ∀ᶠ (P : Place k F) in Filter.cofinite, a P ∈ P.integers := by
  simp only [mem_repartitionSpace_iff, Place.mem_integers_iff]

/-- The constant repartition $`1` is a repartition. -/
theorem one_mem_repartitionSpace : (1 : Place k F → F) ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff]
  exact Filter.Eventually.of_forall fun P ↦ by simp

/-- $`A_F` is closed under multiplication: it is a subring of {lean}`Place k F → F`, not merely a
{lean}`k`-subspace. -/
theorem mul_mem_repartitionSpace {a b : Place k F → F} (ha : a ∈ repartitionSpace k F)
    (hb : b ∈ repartitionSpace k F) : a * b ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff] at ha hb ⊢
  refine (Filter.Eventually.and ha hb).mono fun P h ↦ ?_
  rw [Pi.mul_apply, map_mul]
  exact mul_le_one h.1 h.2

/-! ### The filtration by divisors -/

/-- The subspace $`A_F(D)` of the repartition space attached to a divisor {lean}`D` (Stichtenoth,
Definition 1.5.3): the repartitions whose pole at each place $`P` is bounded by $`D(P)`.

The condition is the multiplicative $`v_P(a(P)) \le \exp(D(P))` at every place, entrywise the
condition defining {name}`TauCeti.riemannRochSpace`. In particular $`0 \in A_F(D)` definitionally,
for every {lean}`D`, which the additive form $`\operatorname{ord}_P(a(P)) \ge -D(P)` would get
wrong. -/
noncomputable def adeleFiltration (D : Divisor k F) : Submodule k (Place k F → F) where
  carrier := {a | ∀ P : Place k F, P.valuation (a P) ≤ WithZero.exp (D.coeff P)}
  add_mem' {a b} ha hb P := (P.valuation.map_add (a P) (b P)).trans (max_le (ha P) (hb P))
  zero_mem' P := by simp
  smul_mem' c a ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
      exact ha P

/-- Membership in $`A_F(D)`, unfolded: the poles of the entries are bounded by {lean}`D`. -/
@[simp]
theorem mem_adeleFiltration_iff {D : Divisor k F} {a : Place k F → F} :
    a ∈ adeleFiltration D ↔ ∀ P : Place k F, P.valuation (a P) ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)

/-- The additive form of the bound: at each place with a nonzero entry the order is at least
$`-D(P)`. The nonvanishing guard is not a hypothesis but part of the statement, because
$`\operatorname{ord}_P 0 = 0` is a junk value: a zero entry satisfies the multiplicative bound at
every place, including those where $`D(P) < 0`. -/
theorem mem_adeleFiltration_iff_neg_le_ord {D : Divisor k F} {a : Place k F → F} :
    a ∈ adeleFiltration D ↔ ∀ P : Place k F, a P ≠ 0 → -D.coeff P ≤ P.ord (a P) := by
  refine forall_congr' fun P ↦ ?_
  rcases eq_or_ne (a P) 0 with h | h
  · simp [h]
  · rw [P.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp]
    exact ⟨fun hle _ ↦ by omega, fun hle ↦ by have := hle h; omega⟩

/-- $`A_F(0)` consists of the everywhere integral repartitions. -/
theorem mem_adeleFiltration_zero_iff {a : Place k F → F} :
    a ∈ adeleFiltration (0 : Divisor k F) ↔ ∀ P : Place k F, a P ∈ P.integers := by
  simp [Place.mem_integers_iff]

/-- Enlarging the divisor enlarges the subspace. -/
theorem adeleFiltration_mono {D E : Divisor k F} (h : D ≤ E) :
    adeleFiltration D ≤ adeleFiltration E := fun _ ha P ↦
  (ha P).trans (WithZero.exp_le_exp.mpr (WeilDivisor.coeff_le_coeff h P))

/-- *The filtration turns suprema of divisors into sums of subspaces*: $`A_F(D \sqcup E)` is the sum
of $`A_F(D)` and $`A_F(E)`. -/
@[simp]
theorem adeleFiltration_sup (D E : Divisor k F) :
    adeleFiltration (D ⊔ E) = adeleFiltration D ⊔ adeleFiltration E := by
  -- The inclusion that has content is `≤`: a repartition bounded by `D ⊔ E` respects, at each
  -- place separately, one of the two bounds, so assigning each entry to a side splits it as a
  -- sum.
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (adeleFiltration_mono le_sup_left) (adeleFiltration_mono le_sup_right))
  classical
  set a₁ : Place k F → F :=
    fun P => if P.valuation (a P) ≤ WithZero.exp (D.coeff P) then a P else 0 with ha₁
  have h₁ : a₁ ∈ adeleFiltration D := by
    refine mem_adeleFiltration_iff.mpr fun P ↦ ?_
    by_cases h : P.valuation (a P) ≤ WithZero.exp (D.coeff P) <;> simp [ha₁, h]
  have h₂ : a - a₁ ∈ adeleFiltration E := by
    refine mem_adeleFiltration_iff.mpr fun P ↦ ?_
    by_cases h : P.valuation (a P) ≤ WithZero.exp (D.coeff P)
    · simp [ha₁, h]
    · have hmax := mem_adeleFiltration_iff.mp ha P
      rw [WeilDivisor.coeff_sup,
        Monotone.map_sup (fun _ _ hle ↦ WithZero.exp_le_exp.mpr hle) (D.coeff P) (E.coeff P)]
        at hmax
      have : P.valuation (a P) ≤ WithZero.exp (E.coeff P) :=
        (le_sup_iff.mp hmax).resolve_left h
      simpa [ha₁, h] using this
  exact Submodule.mem_sup.mpr ⟨a₁, h₁, a - a₁, h₂, by ring⟩

/-- The filtration is directed: any two of its members are contained in a third, namely the one
attached to the pointwise maximum of the two divisors. -/
theorem directed_adeleFiltration :
    Directed (· ≤ ·) (adeleFiltration : Divisor k F → Submodule k (Place k F → F)) :=
  fun D E ↦ ⟨D ⊔ E, adeleFiltration_mono le_sup_left, adeleFiltration_mono le_sup_right⟩

/-- Every $`A_F(D)` consists of repartitions: outside the support of {lean}`D` its defining bound
reads $`v_P(a(P)) \le \exp(0) = 1`. -/
theorem adeleFiltration_le_repartitionSpace (D : Divisor k F) :
    adeleFiltration D ≤ repartitionSpace k F := by
  intro a ha
  rw [mem_repartitionSpace_iff_finite]
  refine (D.support.finite_toSet).subset fun P hP ↦ ?_
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff]
  intro hD
  exact hP (by simpa only [hD, WithZero.exp_zero] using ha P)

/-- Every repartition is bounded by some divisor: the exceptional set is finite, and the pole orders
$`\max(0, -\operatorname{ord}_P(a(P)))` of the entries there are the coefficients of a divisor that
works. -/
theorem exists_mem_adeleFiltration {a : Place k F → F} (ha : a ∈ repartitionSpace k F) :
    ∃ D : Divisor k F, a ∈ adeleFiltration D := by
  classical
  have hfin : {P : Place k F | ¬ P.valuation (a P) ≤ 1}.Finite :=
    mem_repartitionSpace_iff_finite.mp ha
  refine ⟨Finsupp.onFinset hfin.toFinset (fun P ↦ max 0 (-P.ord (a P))) ?_, ?_⟩
  · intro P hP
    rw [Set.Finite.mem_toFinset]
    have hord : P.ord (a P) < 0 := by
      by_contra hle
      exact hP (max_eq_left (by omega))
    have hne : a P ≠ 0 := fun h ↦ by simp [h, Place.ord_zero] at hord
    intro hcon
    rw [P.valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hcon
    omega
  · intro P
    rcases eq_or_ne (a P) 0 with h | h
    · simp [h]
    · rw [P.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp]
      exact le_max_right _ _

/-- *The filtration exhausts the repartition space*: $`A_F = \bigsqcup_D A_F(D)`. -/
theorem repartitionSpace_eq_iSup :
    ⨆ D : Divisor k F, adeleFiltration D = repartitionSpace k F := by
  refine le_antisymm (iSup_le adeleFiltration_le_repartitionSpace) fun a ha ↦ ?_
  obtain ⟨D, hD⟩ := exists_mem_adeleFiltration ha
  exact le_iSup (fun D : Divisor k F ↦ adeleFiltration D) D hD

/-- *The filtration exhausts the repartition space*, as the literal union of sets:
$`A_F = \bigcup_D A_F(D)`.  The union is directed by {name}`TauCeti.directed_adeleFiltration`. -/
theorem coe_repartitionSpace_eq_iUnion :
    (repartitionSpace k F : Set (Place k F → F)) =
      ⋃ D : Divisor k F, (adeleFiltration D : Set (Place k F → F)) := by
  ext a
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨exists_mem_adeleFiltration, fun ⟨D, hD⟩ ↦ adeleFiltration_le_repartitionSpace D hD⟩

/-! ### The diagonal copy of $`F` -/

variable (k F) in
/-- The diagonal copy of {lean}`F` inside {lean}`Place k F → F`: the constant families. Together
with {forward}`TauCeti.diagonalRepartitions_le_repartitionSpace` this is the embedding
$`F \hookrightarrow A_F` of Stichtenoth, Definition 1.5.2. -/
noncomputable def diagonalRepartitions : Submodule k (Place k F → F) :=
  LinearMap.range (Pi.constAlgHom k (Place k F) F).toLinearMap

/-- Membership in the diagonal: a repartition is diagonal exactly when it is constant. -/
theorem mem_diagonalRepartitions_iff {a : Place k F → F} :
    a ∈ diagonalRepartitions k F ↔ ∃ f : F, Function.const (Place k F) f = a := by
  rw [diagonalRepartitions, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf⟩⟩

/-- The constant families are diagonal. -/
theorem const_mem_diagonalRepartitions (f : F) :
    Function.const (Place k F) f ∈ diagonalRepartitions k F :=
  mem_diagonalRepartitions_iff.mpr ⟨f, rfl⟩

/-- *The diagonal embedding $`F \hookrightarrow A_F`* at the level of elements: a function of an
algebraic function field is integral at all but finitely many places, because it has only finitely
many poles (Stichtenoth, Corollary 1.3.4). -/
theorem const_mem_repartitionSpace (hF : IsFunctionField k F) (f : F) :
    Function.const (Place k F) f ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff_finite]
  refine (Place.finite_setOf_ord_ne_zero hF f).subset fun P hP ↦ ?_
  have hf : f ≠ 0 := by
    rintro rfl
    exact hP (by simp)
  have hP' : ¬ P.valuation f ≤ 1 := hP
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_le_exp] at hP'
  exact fun hcon ↦ hP' (by omega)

/-- *The diagonal embedding $`F \hookrightarrow A_F`*: the constant families are repartitions. -/
theorem diagonalRepartitions_le_repartitionSpace (hF : IsFunctionField k F) :
    diagonalRepartitions k F ≤ repartitionSpace k F := by
  intro a ha
  obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp ha
  exact const_mem_repartitionSpace hF f

/-- A constant family lies in $`A_F(D)` exactly when its value lies in $`L(D)`: the two
conditions are literally the same, since $`A_F(D)` is the entrywise $`L(D)` condition. -/
theorem const_mem_adeleFiltration_iff {D : Divisor k F} {f : F} :
    Function.const (Place k F) f ∈ adeleFiltration D ↔ f ∈ riemannRochSpace D := by
  simp only [mem_adeleFiltration_iff, mem_riemannRochSpace_iff, Function.const_apply]

/-- *$`F \cap A_F(D) = L(D)`*: the diagonal meets the {lean}`D`-th step of the filtration in exactly
the Riemann–Roch space of {lean}`D`.  This is the lemma that makes the repartition quotients compute
the index of specialty. -/
theorem diagonalRepartitions_inf_adeleFiltration (D : Divisor k F) :
    diagonalRepartitions k F ⊓ adeleFiltration D =
      (riemannRochSpace D).map (Pi.constAlgHom k (Place k F) F).toLinearMap := by
  ext a
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hdiag, hfilt⟩
    obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hdiag
    exact ⟨f, const_mem_adeleFiltration_iff.mp hfilt, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨const_mem_diagonalRepartitions f, const_mem_adeleFiltration_iff.mpr hf⟩

/-- *The relative form of $`F \cap A_F(D) = L(D)`* (Stichtenoth, in the proof of Theorem 1.5.4): for
$`D \le E`, a repartition bounded by {lean}`E` that differs from a constant by a repartition bounded
by {lean}`D` differs from a constant of $`L(E)`, so that

$`A_F(E) \cap (A_F(D) + F) = A_F(D) + L(E)`.

Given $`A_F(D) \le A_F(E)` this is the modular law for the lattice of subspaces followed by
{name}`TauCeti.diagonalRepartitions_inf_adeleFiltration`. -/
theorem adeleFiltration_inf_sup_diagonalRepartitions {D E : Divisor k F} (h : D ≤ E) :
    adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F) =
      adeleFiltration D ⊔
        (riemannRochSpace E).map (Pi.constAlgHom k (Place k F) F).toLinearMap := by
  rw [inf_comm, sup_inf_assoc_of_le _ (adeleFiltration_mono h),
    diagonalRepartitions_inf_adeleFiltration]

/-- The constant repartition of a function of $`L(E)` is bounded by {lean}`E`, and is a constant, so
it lies in $`A_F(E) \cap (A_F(D) + F)`. -/
theorem const_mem_adeleFiltration_inf_sup_diagonalRepartitions (D : Divisor k F)
    {E : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace E) :
    Function.const (Place k F) f ∈
      adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F) :=
  ⟨const_mem_adeleFiltration_iff.mpr hf,
    Submodule.mem_sup_right (const_mem_diagonalRepartitions f)⟩

/-- Membership in $`A_F(D) + F`, the subspace whose cokernel in $`A_F` computes the index of
specialty: a repartition lies in it exactly when subtracting a single constant brings it into
$`A_F(D)`. -/
theorem mem_adeleFiltration_sup_diagonalRepartitions_iff {D : Divisor k F}
    {a : Place k F → F} :
    a ∈ adeleFiltration D ⊔ diagonalRepartitions k F ↔
      ∃ f : F, (fun P ↦ a P - f) ∈ adeleFiltration D := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hz
    refine ⟨f, ?_⟩
    have hfun : (fun P ↦ (y + Function.const (Place k F) f) P - f) = y := by
      funext P
      simp
    rw [hfun]
    exact hy
  · rintro ⟨f, hf⟩
    refine ⟨fun P ↦ a P - f, hf, Function.const (Place k F) f,
      const_mem_diagonalRepartitions f, ?_⟩
    funext P
    simp

/-- $`A_F(D) + F` is a subspace of the repartition space. -/
theorem adeleFiltration_sup_diagonalRepartitions_le (hF : IsFunctionField k F)
    (D : Divisor k F) :
    adeleFiltration D ⊔ diagonalRepartitions k F ≤ repartitionSpace k F :=
  sup_le (adeleFiltration_le_repartitionSpace D) (diagonalRepartitions_le_repartitionSpace hF)

/-- The subspace $`(A_F(D) + F) \cap A_F` of the repartition space: the repartitions that differ
from a constant by one whose poles are bounded by {lean}`D`. Its cokernel in $`A_F` is the index of
specialty of {lean}`D`, and a Weil differential bounded by {lean}`D` is a {lean}`k`-linear form
killing it. -/
noncomputable def submoduleOfAdeleFiltrationSupDiagonalRepartitions (D : Divisor k F) :
    Submodule k ↥(repartitionSpace k F) :=
  (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F)

/-- $`(A_F(D) + F) \cap A_F` is $`A_F(D) + F` cut down to $`A_F` in the sense of
{name}`Submodule.submoduleOf`, so that combinator's API applies to it. -/
theorem submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf (D : Divisor k F) :
    submoduleOfAdeleFiltrationSupDiagonalRepartitions D =
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F) := by
  rfl

/-- Membership in $`(A_F(D) + F) \cap A_F` is membership in $`A_F(D) + F` of the underlying family.
-/
@[simp]
theorem mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff {D : Divisor k F}
    {a : ↥(repartitionSpace k F)} :
    a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D ↔
      (a : Place k F → F) ∈ adeleFiltration D ⊔ diagonalRepartitions k F :=
  (Iff.rfl)

/-- Enlarging the divisor enlarges $`(A_F(D) + F) \cap A_F`. -/
theorem submoduleOfAdeleFiltrationSupDiagonalRepartitions_mono {D E : Divisor k F} (h : D ≤ E) :
    submoduleOfAdeleFiltrationSupDiagonalRepartitions D ≤
      submoduleOfAdeleFiltrationSupDiagonalRepartitions E :=
  Submodule.comap_mono (sup_le_sup_right (adeleFiltration_mono h) _)

/-! ### Translating the filtration by a principal divisor -/

/-- Multiplying a repartition by a nonzero function {lean}`z` translates the filtration by
$`\operatorname{div}(z)`: the entrywise valuations are all scaled by
$`v_P(z) = \exp(-\operatorname{ord}_P(z))`. -/
theorem smul_mem_adeleFiltration_iff (hF : IsFunctionField k F) (z : Fˣ) (D : Divisor k F)
    (a : Place k F → F) :
    (z : F) • a ∈ adeleFiltration D ↔ a ∈ adeleFiltration (D + Divisor.principal hF z) := by
  refine forall_congr' fun P ↦ ?_
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Pi.smul_apply, smul_eq_mul, map_mul,
    P.valuation_eq_exp_neg_ord (Units.ne_zero z)]
  rcases eq_or_ne (a P) 0 with h | h
  · simp [h]
  · rw [P.valuation_eq_exp_neg_ord h, ← WithZero.exp_add, WithZero.exp_le_exp,
      WithZero.exp_le_exp]
    omega

/-- Multiplying by {lean}`z` carries $`A_F(D)` into $`A_F(D - \operatorname{div}(z))`, the
repartition analogue of
{name (scope := "TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal")}`TauCeti.mul_mem_riemannRochSpace_sub_principal`.
-/
theorem smul_mem_adeleFiltration_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    {D : Divisor k F} {a : Place k F → F} (ha : a ∈ adeleFiltration D) :
    (z : F) • a ∈ adeleFiltration (D - Divisor.principal hF z) := by
  rw [smul_mem_adeleFiltration_iff hF z, sub_add_cancel]
  exact ha

/-- The repartition space is stable under multiplication by a function: it is an {lean}`F`-subspace
of {lean}`Place k F → F`, which is what the {lean}`F`-vector space structure on the Weil
differentials is built from. -/
theorem smul_mem_repartitionSpace (hF : IsFunctionField k F) (f : F) {a : Place k F → F}
    (ha : a ∈ repartitionSpace k F) : f • a ∈ repartitionSpace k F := by
  have h : f • a = Function.const (Place k F) f * a := by
    funext P
    simp [smul_eq_mul]
  rw [h]
  exact mul_mem_repartitionSpace (const_mem_repartitionSpace hF f) ha

/-- The diagonal copy of {lean}`F` is stable under multiplication by a function: a constant times a
constant is a constant. -/
theorem smul_mem_diagonalRepartitions (f : F) {a : Place k F → F}
    (ha : a ∈ diagonalRepartitions k F) : f • a ∈ diagonalRepartitions k F := by
  obtain ⟨g, rfl⟩ := mem_diagonalRepartitions_iff.mp ha
  refine mem_diagonalRepartitions_iff.mpr ⟨f * g, ?_⟩
  funext _
  simp [smul_eq_mul]

/-- Multiplication of repartitions by a function, as a {lean}`k`-algebra map to the {lean}`k`-linear
endomorphisms of the repartition space.  It lands in the repartition space because a function of
an algebraic function field has only finitely many poles. -/
noncomputable def repartitionMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k ↥(repartitionSpace k F) where
  toFun f :=
    { toFun a := ⟨f • (a : Place k F → F), smul_mem_repartitionSpace hF f a.property⟩
      map_add' a b := Subtype.ext (by simp [smul_add])
      map_smul' c a := Subtype.ext (by simp [smul_comm f c]) }
  map_one' := LinearMap.ext fun a ↦ Subtype.ext (by simp)
  map_mul' f g := LinearMap.ext fun a ↦ Subtype.ext (by simp [mul_smul])
  map_zero' := LinearMap.ext fun a ↦ Subtype.ext (by simp)
  map_add' f g := LinearMap.ext fun a ↦ Subtype.ext (by simp [add_smul])
  commutes' c := LinearMap.ext fun a ↦ Subtype.ext (by simp [algebraMap_smul])

/-- Multiplying a repartition by {lean}`f` multiplies each of its entries by {lean}`f`. -/
@[simp]
theorem coe_repartitionMul_apply (hF : IsFunctionField k F) (f : F)
    (a : ↥(repartitionSpace k F)) :
    ((repartitionMul hF f a : ↥(repartitionSpace k F)) : Place k F → F) =
      f • (a : Place k F → F) :=
  (rfl)

/-! ### Repartitions supported at a single place -/

/-- The repartition $`\iota_P x` with the entry $`x` at the place {lean}`P` and $`0` at every other
place (Stichtenoth, Definition 1.7.1), as a {lean}`k`-linear map from $`F` to $`A_F`.

It is {name}`Finsupp.single` at {lean}`P` with entry $`x`, read as a family indexed by all the
places; a finitely supported family is integral outside its support, hence a repartition. -/
noncomputable def singleRepartition (P : Place k F) : F →ₗ[k] ↥(repartitionSpace k F) :=
  LinearMap.codRestrict _ (Finsupp.lcoeFun ∘ₗ Finsupp.lsingle P) fun x ↦
    mem_repartitionSpace_iff_finite.mpr <|
      (Finsupp.single P x).support.finite_toSet.subset fun Q hQ ↦ by
        by_contra hne
        exact hQ (by simp [Finsupp.notMem_support_iff.mp hne])

/-- The entry of $`\iota_P x` at {lean}`P` is {lean}`x`. -/
@[simp]
theorem singleRepartition_self (P : Place k F) (x : F) :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) P = x :=
  Finsupp.single_eq_same

/-- The entries of $`\iota_P x` away from {lean}`P` vanish. -/
@[simp]
theorem singleRepartition_of_ne {P Q : Place k F} (h : Q ≠ P) (x : F) :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) Q = 0 :=
  Finsupp.single_eq_of_ne h

/-- $`\iota_P x` is bounded by {lean}`D` exactly when the pole of {lean}`x` at {lean}`P` is: at
every other place its entry is $`0`, which every divisor bounds.

This is not {attr}`@[simp]`: {name}`TauCeti.mem_adeleFiltration_iff` is, and it rewrites this
left-hand side first, so tagging this one is a simp-normal-form violation that the repository's
environment linter script scripts/lint-env.sh rejects. -/
theorem singleRepartition_mem_adeleFiltration_iff {D : Divisor k F} {P : Place k F} {x : F} :
    ((singleRepartition P x : ↥(repartitionSpace k F)) : Place k F → F) ∈ adeleFiltration D ↔
      P.valuation x ≤ WithZero.exp (D.coeff P) := by
  rw [mem_adeleFiltration_iff]
  refine ⟨fun h ↦ by simpa using h P, fun h Q ↦ ?_⟩
  rcases eq_or_ne Q P with rfl | hQ
  · simpa using h
  · simp [singleRepartition_of_ne hQ]

/-- Multiplying $`\iota_P x` by a function multiplies its entry:
$`f \cdot \iota_P x = \iota_P(f x)`. -/
@[simp]
theorem repartitionMul_singleRepartition (hF : IsFunctionField k F) (f : F) (P : Place k F)
    (x : F) : repartitionMul hF f (singleRepartition P x) = singleRepartition P (f * x) :=
  Subtype.ext <| funext fun Q ↦ by
    rcases eq_or_ne Q P with rfl | hQ
    · simp [coe_repartitionMul_apply]
    · simp [coe_repartitionMul_apply, singleRepartition_of_ne hQ]

end TauCeti
