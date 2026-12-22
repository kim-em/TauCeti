/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.BrauerGroup.Group` is imported publicly: `TauCeti.BrauerGroup.mk` and the group
-- structure occur in the statements below, and `TauCeti.BrauerGroup.mk_eq_one_iff` is what the
-- corollaries run on. It re-exports
-- `TauCeti.Algebra.BrauerGroup.Trivial`, hence `TauCeti.IsBrauerTrivial` and the splitting-side
-- implication `TauCeti.isBrauerTrivial_of_isSplittingField` this file converses, and with it `CSA`,
-- `IsBrauerEquivalent`, `BrauerGroup`, `TauCeti.CSA.of`, `TauCeti.CSA.base` and
-- `TauCeti.Algebra.IsSplittingField`; that is why none of those is imported again here.
public import TauCeti.Algebra.BrauerGroup.Group
-- `Mathlib.LinearAlgebra.Dimension.Constructions` is imported publicly for `Module.finrank`, which
-- occurs in the division-algebra statements below; it also supplies the dimension count
-- `Module.finrank_matrix` used in the proofs.
public import Mathlib.LinearAlgebra.Dimension.Constructions
-- Non-public: `IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing`, the Wedderburn
-- presentation the argument runs on, is used only in the proofs; no statement here mentions it.
import TauCeti.Algebra.CentralSimple.Wedderburn
-- Non-public: `TauCeti.card_eq_of_ringEquiv_matrix` and
-- `TauCeti.length_eq_card_of_ringEquiv_matrix`, the invariance of the size of a matrix
-- presentation, are the engine of the proofs and are mentioned by no exported statement.
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# A Brauer-trivial algebra is split

{module}`TauCeti.Algebra.BrauerGroup.Trivial` proves that an algebra *split* by its own base field
-- one isomorphic to a full matrix algebra $`M_n(K)` -- has the identity Brauer class, and leaves
the converse open: nothing there rules out an algebra that becomes a matrix algebra only after
passing to matrices over it. This file closes that gap, and so identifies the identity class of
{forward_lean}`BrauerGroup K` exactly.

The missing ingredient is the *uniqueness of the size of a matrix presentation*, proved in
{module}`TauCeti.RingTheory.Semisimple.MatrixDivisionRing`. Given a $`K`-algebra isomorphism
$`M_p(A) \simeq M_q(K)`, write a $`K`-algebra isomorphism $`A \simeq M_r(D)` for a central division
algebra $`D` ({name}`IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing`). Then $`M_p(A)` is
presented as a matrix ring over a division ring in two ways, of sizes $`p \cdot r` over $`D` and
$`q` over $`K`, so {name}`TauCeti.card_eq_of_ringEquiv_matrix` forces $`p \cdot r = q`. Comparing
dimensions, $`p^2 \cdot \dim_K A = q^2 = p^2 r^2`, so $`\dim_K A = r^2`, and the Wedderburn
dimension count $`\dim_K A = r^2 \cdot \dim_K D` collapses $`D` to $`K`. Hence a $`K`-algebra
isomorphism $`A \simeq M_r(K)` already.

A consequence follows for division algebras: a *central division algebra* has the identity Brauer
class only if it _is_ the base field, since a division ring is a matrix ring only in size one (its
regular module has length one). This is the base case of the statement that each Brauer class has a
unique division-algebra representative, and it is the standard source of _nonidentity_ classes,
hence of the hypothesis that {name}`TauCeti.BrauerGroup.orderOf_mk_eq_two` needs to sharpen
{name}`TauCeti.BrauerGroup.orderOf_mk_dvd_two`; the real quaternions are the worked example, in
{module -checked}`TauCeti.Algebra.BrauerGroup.Quaternion`.

## Main results

* {forward}`TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial`: *a Brauer-trivial algebra is
  split by its own base field*, the converse of {name}`TauCeti.isBrauerTrivial_of_isSplittingField`,
  packaged as the equivalences {forward}`TauCeti.isBrauerTrivial_iff_isSplittingField` and
  {forward}`TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField`.
* {forward}`TauCeti.isBrauerTrivial_iff_finrank_eq_one`: *a central division algebra is Brauer
  trivial exactly when it is the base field*, with
  {forward}`TauCeti.baseFieldAlgEquivOfIsBrauerTrivial` the isomorphism this produces and
  {forward}`TauCeti.BrauerGroup.mk_eq_one_iff_finrank_eq_one` the form for classes. Its easy
  direction holds for every central simple algebra:
  {forward}`TauCeti.BrauerGroup.mk_eq_one_of_finrank_eq_one`.

## Implementation notes

Only the size half of the Wedderburn uniqueness is used, in the form
{name}`TauCeti.card_eq_of_ringEquiv_matrix`: the division ring is pinned here by a dimension count
instead, which keeps the argument inside {name}`Module.finrank` and avoids having to promote the
ring isomorphism $`D \simeq_{+*} K` that {name}`TauCeti.wedderburn_data_unique` also supplies to an
isomorphism of $`K`-algebras.

The general {name (full := TauCeti.IsBrauerTrivial)}`IsBrauerTrivial` equivalence is the
{tactic}`simp` normal form of {name}`TauCeti.IsBrauerTrivial`. The division-algebra equivalence is
deliberately not a {tactic}`simp` lemma: after importing
{module -checked}`TauCeti.Algebra.BrauerGroup.Division`, simplification instead passes through
{name (scope := "TauCeti.Algebra.BrauerGroup.Division")}`TauCeti.BrauerGroup.isBrauerEquivalent_iff_nonempty_algEquiv`
and Mathlib's {name}`Module.nonempty_algEquiv_iff_finrank_eq_one`. The two
{name}`TauCeti.BrauerGroup.mk` forms are likewise not {tactic}`simp` lemmas because
{name}`TauCeti.BrauerGroup.mk_eq_one_iff` already normalizes their left-hand sides.

As in {module}`TauCeti.Algebra.BrauerGroup.Trivial`, the statements mentioning
{name}`TauCeti.CSA.base` of $`K` are for a {forward_lean}`CSA.{u, u} K`, an algebra in the
universe of its own base field, because Mathlib's {name}`IsBrauerEquivalent` relates two algebras
in one universe.

## References

See P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, CUP (2006), §2.4, and
R. S. Pierce, _Associative Algebras_, Springer GTM 88 (1982), Chapter 12.
-/

public section

namespace TauCeti

universe u

section CentralSimple

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-! ### A Brauer-trivial algebra is split by its own base field -/

/-- *A Brauer-trivial algebra is split by its own base field*: if a $`K`-algebra isomorphism
$`M_p(A) \simeq M_q(K)` for some positive $`p` and $`q`, then already a $`K`-algebra isomorphism
$`A \simeq M_r(K)`.

This is the converse of {name}`TauCeti.isBrauerTrivial_of_isSplittingField`, and it is not formal:
it needs the uniqueness of the Wedderburn data. -/
theorem Algebra.isSplittingField_self_of_isBrauerTrivial (h : IsBrauerTrivial (CSA.of K A)) :
    Algebra.IsSplittingField K A K := by
  obtain ⟨p, q, hp, -, ⟨e⟩⟩ := h
  have e' : Matrix (Fin p) (Fin p) A ≃ₐ[K] Matrix (Fin q) (Fin q) K := e
  obtain ⟨r, hr, D, _, _, _, _, hrank, ⟨f⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  -- The second presentation of `Mₚ(A)`, of size `p * r` and over `D`.
  have g : Matrix (Fin p) (Fin p) A ≃ₐ[K] Matrix (Fin (p * r)) (Fin (p * r)) D :=
    (f.mapMatrix (m := Fin p)).trans <| (Matrix.compAlgEquiv (Fin p) (Fin r) D K).trans <|
      Matrix.reindexAlgEquiv K D finProdFinEquiv
  have hsize : p * r = q := by
    simpa using card_eq_of_ringEquiv_matrix g.toRingEquiv e'.toRingEquiv
  -- `dim_K A = r ^ 2`, by comparing the dimensions of the two sides of `e'`.
  have hA : Module.finrank K A = r ^ 2 := by
    have h1 : Module.finrank K (Matrix (Fin p) (Fin p) A) = p * p * Module.finrank K A := by
      rw [Module.finrank_matrix, Fintype.card_fin]
    have h2 : Module.finrank K (Matrix (Fin q) (Fin q) K) = q * q := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have h3 := e'.toLinearEquiv.finrank_eq
    rw [h1, h2, ← hsize] at h3
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Nat.mul_ne_zero hp hp)) ?_
    rw [h3]; ring
  -- So the Wedderburn division algebra is one-dimensional, hence is `K`.
  have hD : Module.finrank K D = 1 := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero 2 (NeZero.ne r))) ?_
    rw [mul_one, ← hrank]
    exact hA
  exact (Algebra.isSplittingField_self_iff K A).2 ⟨r, ⟨f.trans (AlgEquiv.mapMatrix
    (AlgEquiv.ofBijective (_root_.Algebra.ofId K D)
      (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hD)).symm)⟩⟩

/-- *Brauer triviality is exactly splitting by the base field.*

This is the {tactic}`simp` normal form of {name}`TauCeti.IsBrauerTrivial` for a general central
simple algebra; it is at low priority so that the sharper
{forward}`TauCeti.isBrauerTrivial_iff_finrank_eq_one` wins on a division algebra, whose
{name}`IsBrauerTrivial` hypothesis matches both. -/
@[simp low]
theorem isBrauerTrivial_iff_isSplittingField :
    IsBrauerTrivial (CSA.of K A) ↔ Algebra.IsSplittingField K A K :=
  ⟨Algebra.isSplittingField_self_of_isBrauerTrivial K A, isBrauerTrivial_of_isSplittingField K⟩

/-- *A Brauer class is the identity exactly when its algebras are split by the base field.* This
is the sharp form of {name}`TauCeti.BrauerGroup.mk_eq_one_of_isSplittingField`.

Not a {tactic}`simp` lemma: {name}`TauCeti.BrauerGroup.mk_eq_one_iff` is one already, so
{tactic}`simp` reaches the right-hand side through it. -/
theorem BrauerGroup.mk_eq_one_iff_isSplittingField :
    BrauerGroup.mk (CSA.of K A) = 1 ↔ Algebra.IsSplittingField K A K :=
  BrauerGroup.mk_eq_one_iff.trans (isBrauerTrivial_iff_isSplittingField K A)

end CentralSimple

/-! ### One-dimensional algebras -/

/-- *A one-dimensional central simple algebra has identity Brauer class*: the structure map
identifies it with the base field. -/
theorem BrauerGroup.mk_eq_one_of_finrank_eq_one {K : Type u} [Field K] (A : CSA.{u, u} K)
    (h : Module.finrank K A = 1) : BrauerGroup.mk A = 1 :=
  (BrauerGroup.mk_eq_mk_of_algEquiv (A := A) (B := CSA.base K)
    (AlgEquiv.ofBijective (_root_.Algebra.ofId K A)
      (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)).symm).trans
    BrauerGroup.mk_base

/-! ### The Brauer class of a central division algebra -/

section DivisionRing

variable (K : Type u) [Field K] (D : Type u) [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- *A central division algebra is Brauer trivial exactly when it is the base field.*

This is the base case of the statement that every Brauer class has a unique division-algebra
representative, and it is what makes a Brauer group nontrivial in practice: exhibiting a central
division algebra of dimension greater than one exhibits a nonidentity class.

Not a {tactic}`simp` lemma:
{name (scope := "TauCeti.Algebra.BrauerGroup.Division")}`TauCeti.BrauerGroup.isBrauerEquivalent_iff_nonempty_algEquiv`
already rewrites the left-hand side, and {name}`Module.nonempty_algEquiv_iff_finrank_eq_one` is the
dimension criterion for what it leaves. -/
theorem isBrauerTrivial_iff_finrank_eq_one :
    IsBrauerTrivial (CSA.of K D) ↔ Module.finrank K D = 1 := by
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := (Algebra.isSplittingField_self_iff K D).1
      (Algebra.isSplittingField_self_of_isBrauerTrivial K D h)
    have hlen : Module.length D D = (Fintype.card (Fin n) : ℕ∞) :=
      length_eq_card_of_ringEquiv_matrix e.toRingEquiv
    rw [Module.length_eq_one, Fintype.card_fin] at hlen
    have hn : n = 1 := by exact_mod_cast hlen.symm
    subst hn
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  · exact fun h => BrauerGroup.mk_eq_one_iff.1 (BrauerGroup.mk_eq_one_of_finrank_eq_one _ h)

/-- *A Brauer-trivial central division algebra is the base field*, as an isomorphism of
{lean}`K`-algebras. This is the division-algebra companion of
{name}`TauCeti.baseFieldAlgEquivOfFinite`, with the finiteness hypothesis there replaced by
triviality of the Brauer class. -/
noncomputable def baseFieldAlgEquivOfIsBrauerTrivial (h : IsBrauerTrivial (CSA.of K D)) :
    D ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (_root_.Algebra.ofId K D)
    (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.1
      ((isBrauerTrivial_iff_finrank_eq_one K D).1 h))).symm

/-- The inverse of {name}`TauCeti.baseFieldAlgEquivOfIsBrauerTrivial` is the structure map. -/
@[simp]
theorem baseFieldAlgEquivOfIsBrauerTrivial_symm_apply (h : IsBrauerTrivial (CSA.of K D)) (a : K) :
    (baseFieldAlgEquivOfIsBrauerTrivial K D h).symm a = algebraMap K D a :=
  (rfl)

/-- {name}`TauCeti.baseFieldAlgEquivOfIsBrauerTrivial` is a section of the structure map. -/
@[simp]
theorem algebraMap_baseFieldAlgEquivOfIsBrauerTrivial (h : IsBrauerTrivial (CSA.of K D)) (x : D) :
    algebraMap K D (baseFieldAlgEquivOfIsBrauerTrivial K D h x) = x := by
  rw [← baseFieldAlgEquivOfIsBrauerTrivial_symm_apply K D h, AlgEquiv.symm_apply_apply]

/-- *The Brauer class of a central division algebra is the identity exactly when the algebra is
one-dimensional.*

Not a {tactic}`simp` lemma, for the same reason as
{name}`TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField`. -/
theorem BrauerGroup.mk_eq_one_iff_finrank_eq_one :
    BrauerGroup.mk (CSA.of K D) = 1 ↔ Module.finrank K D = 1 :=
  BrauerGroup.mk_eq_one_iff.trans (isBrauerTrivial_iff_finrank_eq_one K D)

end DivisionRing

end TauCeti
