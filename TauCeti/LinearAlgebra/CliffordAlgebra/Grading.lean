/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.GradedAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading the $`\mathbb{Z}/2`-grading: base cases, exterior bases, and ordered products

An induction over the $`\mathbb{Z}/2`-grading of a Clifford algebra — Mathlib's
{name}`CliffordAlgebra.evenOdd_induction` — hands its base case back as membership in a power of
$`\operatorname{range}(\iota(Q))` whose exponent is a {name}`ZMod.val`. Since
{lean}`(0 : ZMod 2).val` is $`0` and {lean}`(1 : ZMod 2).val` is $`1`, that membership says "a
scalar" in the even case and "a vector" in the odd one. Reading it that way is bookkeeping that
every such induction repeats, so it is recorded here once and shared.

In the other direction, the ordered product $`\prod_{i} \iota(Q)(l_i)` of a list of vectors — the
spelling {module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic` uses for the
volume element — is homogeneous of degree {name}`List.length` of $`l`, which is Mathlib's
{name}`SetLike.list_prod_map_mem_graded` for the graded monoid {name}`CliffordAlgebra.evenOdd` $`Q`
with the degree of each factor read off {name}`CliffordAlgebra.ι_mem_evenOdd_one`. Reading it off by
the parity of the length is what matters downstream.

The grade involution acts on the graded piece of parity $`p` by the sign $`(-1)^p`, combining
Mathlib's {name}`CliffordAlgebra.involute_eq_of_mem_even` and
{name}`CliffordAlgebra.involute_eq_of_mem_odd` into one statement indexed by the parity. Once $`2`
is invertible, the two graded pieces are the eigenspaces of the grade involution: the even part is
its fixed space and the odd part its $`-1`-eigenspace. Mathlib proves one implication of each (the
two lemmas above) and leaves the converses as a TODO; they are recorded here. This is the form in
which the grading is transported along maps commuting with the involution, such as extension of
scalars. On a module over the Clifford algebra, an operator anticommuting with Clifford
multiplication by every vector intertwines multiplication by any Clifford element with
multiplication by its grade involute.

The coordinate basis of an exterior algebra is homogeneous for this grading: the basis vector
indexed by $`s` has degree {name}`Finset.card` of $`s`, and — over a nontrivial ring, where a basis
vector is nonzero and the two graded pieces meet only in $`0` — that degree is the _only_ one it
has. This statement belongs to the grading API independently of any spin representation.

## Main definitions

* {forward}`CliffordAlgebra.evenOddProdEquiv`: $`R`-linear equivalence
  $`\operatorname{evenOdd}(Q, 0) \times \operatorname{evenOdd}(Q, 1) \simeq_{R}
  \operatorname{CliffordAlgebra}(Q)` from the complementary $`\mathbb{Z}/2`-grading.

## Main results

* {forward}`CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero`: in the even base case the
  element is a scalar.
* {forward}`CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one`: in the odd base case it is a vector.
* {forward}`CliffordAlgebra.ι_range_pow_le_evenOdd`: the $`n`-th power of the range of $`\iota` lies
  in the graded piece of degree $`n`.
* {forward}`CliffordAlgebra.prod_map_ι_mem_evenOdd`: an ordered product of $`n` generators is
  homogeneous of degree $`n`, and
  {forward}`CliffordAlgebra.prod_map_ι_mem_evenOdd_zero_of_even_length` and
  {forward}`CliffordAlgebra.prod_map_ι_mem_evenOdd_one_of_odd_length` read that off in the even and
  the odd case.
* {forward}`CliffordAlgebra.evenOddProdEquiv_apply`,
  {forward}`CliffordAlgebra.evenOddProdEquiv_symm_apply_of_mem_even`, and
  {forward}`CliffordAlgebra.evenOddProdEquiv_symm_apply_of_mem_odd`: forward and homogeneous-summand
  inverse evaluation of {forward (full := CliffordAlgebra.evenOddProdEquiv)}`evenOddProdEquiv`.
* {forward}`CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd`: the grade involution acts on the
  graded piece of parity $`p` by $`(-1)^p`.
* {forward}`CliffordAlgebra.apply_smul_eq_involute_smul`: an operator on a Clifford module
  anticommuting with every vector intertwines Clifford multiplication with the grade involution.
* {forward}`CliffordAlgebra.involute_eq_self_iff` and
  {forward}`CliffordAlgebra.involute_eq_neg_iff`: with $`2` invertible, the even and odd parts are
  the $`\pm1`-eigenspaces of the grade involution.
* {forward}`CliffordAlgebra.mem_evenOdd_of_mul_eq_algebraMap`: an inverse up to a scalar of a
  homogeneous element is homogeneous of the same parity.
* {forward}`Module.Basis.exteriorAlgebra_mem_evenOdd_card`: an exterior coordinate-basis vector is
  homogeneous of degree given by the cardinality of its index set, and
  {forward}`Module.Basis.exteriorAlgebra_mem_evenOdd_iff` says that this is the only degree it has.
* {forward}`Module.Basis.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero`: an exterior element is
  homogeneous of a given parity exactly when its coordinates vanish at every index set of the
  other parity.
-/

public section


universe u v w

namespace CliffordAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- An element of the {lean}`(0 : ZMod 2).val`-th power of the range of {name}`ι` is a scalar. This
is the $`i = 0` half of the $`\operatorname{range}(\iota)^i` hypothesis of
{name}`CliffordAlgebra.evenOdd_induction`.
-/
theorem exists_algebraMap_of_mem_range_ι_pow_zero {v : CliffordAlgebra Q}
    (hv : v ∈ LinearMap.range (ι Q) ^ (0 : ZMod 2).val) :
    ∃ r : R, algebraMap R (CliffordAlgebra Q) r = v :=
  Submodule.mem_one.mp hv

/-- An element of the {lean}`(1 : ZMod 2).val`-th power of the range of {name}`ι` is a vector. This
is the $`i = 1` half of the $`\operatorname{range}(\iota)^i` hypothesis of
{name}`CliffordAlgebra.evenOdd_induction`.
-/
theorem exists_ι_of_mem_range_ι_pow_one {v : CliffordAlgebra Q}
    (hv : v ∈ LinearMap.range (ι Q) ^ (1 : ZMod 2).val) : ∃ a, ι Q a = v := by
  simpa [ZMod.val_one] using hv

/-- *The {lean}`n`-th power of the vectors is homogeneous of degree {lean}`n`* for the
$`\mathbb{Z}/2` grading: it is one of the summands defining {lean}`CliffordAlgebra.evenOdd Q n`. -/
theorem ι_range_pow_le_evenOdd (n : ℕ) :
    LinearMap.range (ι Q) ^ n ≤ evenOdd Q (n : ZMod 2) := by
  rw [evenOdd]
  exact le_iSup (fun j : {m : ℕ // (m : ZMod 2) = (n : ZMod 2)} => LinearMap.range (ι Q) ^ (j : ℕ))
    ⟨n, rfl⟩

/-- *An ordered product of $`n` generators is homogeneous of degree $`n`* for the $`\mathbb{Z}/2`
grading. -/
theorem prod_map_ι_mem_evenOdd (l : List M) :
    (l.map (ι Q)).prod ∈ evenOdd Q (l.length : ZMod 2) := by
  simpa using SetLike.list_prod_map_mem_graded (A := evenOdd Q) l (fun _ => (1 : ZMod 2)) (ι Q)
    fun j _ => ι_mem_evenOdd_one Q j

/-- *The ordered product of an even number of vectors is even.* -/
theorem prod_map_ι_mem_evenOdd_zero_of_even_length {l : List M} (hlen : Even l.length) :
    (l.map (ι Q)).prod ∈ evenOdd Q 0 := by
  have h : (l.length : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod l.length 2, Nat.even_iff.mp hlen, Nat.cast_zero]
  exact h ▸ prod_map_ι_mem_evenOdd l

/-- *The ordered product of an odd number of vectors is odd.* -/
theorem prod_map_ι_mem_evenOdd_one_of_odd_length {l : List M} (hlen : Odd l.length) :
    (l.map (ι Q)).prod ∈ evenOdd Q 1 := by
  have h : (l.length : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod l.length 2, Nat.odd_iff.mp hlen, Nat.cast_one]
  exact h ▸ prod_map_ι_mem_evenOdd l

/-- The canonical linear equivalence {lean}`(evenOdd Q 0 × evenOdd Q 1) ≃ₗ[R] CliffordAlgebra Q`
from the complementary $`\mathbb{Z}/2`-grading of {lean}`CliffordAlgebra Q`. -/
noncomputable def evenOddProdEquiv (Q : QuadraticForm R M) :
    (evenOdd Q 0 × evenOdd Q 1) ≃ₗ[R] CliffordAlgebra Q :=
  (evenOdd Q 0).prodEquivOfIsCompl (evenOdd Q 1) (evenOdd_isCompl Q)

/-- {name}`CliffordAlgebra.evenOddProdEquiv` sums the even and odd components. -/
@[simp]
theorem evenOddProdEquiv_apply (x : evenOdd Q 0 × evenOdd Q 1) :
    evenOddProdEquiv Q x = (x.1 : CliffordAlgebra Q) + (x.2 : CliffordAlgebra Q) :=
  Submodule.coe_prodEquivOfIsCompl' (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q) x

/-- An even element maps under {lean}`(evenOddProdEquiv Q).symm` to $`(\langle x, hx\rangle, 0)`. -/
@[simp]
theorem evenOddProdEquiv_symm_apply_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    (evenOddProdEquiv Q).symm x = (⟨x, hx⟩, 0) :=
  Submodule.prodEquivOfIsCompl_symm_apply_left (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q)
    ⟨x, hx⟩

/-- An odd element maps under {lean}`(evenOddProdEquiv Q).symm` to $`(0, \langle x, hx\rangle)`. -/
@[simp]
theorem evenOddProdEquiv_symm_apply_of_mem_odd {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    (evenOddProdEquiv Q).symm x = (0, ⟨x, hx⟩) :=
  Submodule.prodEquivOfIsCompl_symm_apply_right (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q)
    ⟨x, hx⟩

/-! ### The graded pieces as eigenspaces of the grade involution -/

section Involute

/-- Every Clifford element is the sum of an even and an odd element. -/
private theorem exists_add_eq (x : CliffordAlgebra Q) :
    ∃ e ∈ evenOdd Q 0, ∃ o ∈ evenOdd Q 1, e + o = x :=
  Submodule.mem_sup.mp ((evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top)

/-- *The grade involution acts on the graded piece of parity {lean}`p` by the sign $`(-1)^p`.* -/
theorem involute_eq_uzpow_smul_of_mem_evenOdd {p : ZMod 2} {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q p) : involute x = ((-1 : ℤˣ) ^ p) • x := by
  obtain rfl | rfl : p = 0 ∨ p = 1 := by clear hx; revert p; decide
  · rw [involute_eq_of_mem_even hx, uzpow_zero, one_smul]
  · rw [involute_eq_of_mem_odd hx, uzpow_one, Units.neg_smul, one_smul]

/-- *An operator anticommuting with every vector intertwines the grade involution*: if
$`\gamma (c(v) \psi) = -c(v) \gamma \psi` for every vector $`v`, then
$`\gamma(a(\psi)) = \operatorname{involute}(a) \cdot \gamma(\psi)` for every Clifford element
{lean}`a`. -/
theorem apply_smul_eq_involute_smul {E : Type*} [AddCommGroup E] [Module R E]
    [Module (CliffordAlgebra Q) E] [IsScalarTower R (CliffordAlgebra Q) E] {γ : E →ₗ[R] E}
    (hγ : ∀ v (ψ : E), γ (ι Q v • ψ) = -(ι Q v • γ ψ)) (a : CliffordAlgebra Q) (ψ : E) :
    γ (a • ψ) = involute a • γ ψ := by
  induction a using CliffordAlgebra.induction generalizing ψ with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, map_smul, algebraMap_smul]
  | ι v => rw [hγ, involute_ι, neg_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]

variable [Invertible (2 : R)]

/-- *The even part is the fixed space of the grade involution* once $`2` is invertible. Mathlib's
{name}`CliffordAlgebra.involute_eq_of_mem_even` is the reverse implication. -/
theorem involute_eq_self_iff {x : CliffordAlgebra Q} : involute x = x ↔ x ∈ evenOdd Q 0 := by
  refine ⟨fun hx => ?_, involute_eq_of_mem_even⟩
  obtain ⟨e, he, o, ho, rfl⟩ := exists_add_eq x
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho] at hx
  have h2 : (2 : R) • o = 0 := by linear_combination (norm := module) -hx
  simpa [(isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2] using he

/-- *The odd part is the $`-1`-eigenspace of the grade involution* once $`2` is invertible.
Mathlib's {name}`CliffordAlgebra.involute_eq_of_mem_odd` is the reverse implication. -/
theorem involute_eq_neg_iff {x : CliffordAlgebra Q} : involute x = -x ↔ x ∈ evenOdd Q 1 := by
  refine ⟨fun hx => ?_, involute_eq_of_mem_odd⟩
  obtain ⟨e, he, o, ho, rfl⟩ := exists_add_eq x
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho] at hx
  have h2 : (2 : R) • e = 0 := by linear_combination (norm := module) hx
  simpa [(isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2] using ho

end Involute

/-! ### Inverses of homogeneous elements -/

/-- If {lean}`a ∈ evenOdd Q i` and $`a b = b a = \operatorname{algebraMap}(f)` for a scalar
{lean}`f` with $`f \cdot b = b`, then {lean}`b ∈ evenOdd Q i`. This is
{name}`TauCeti.GradedAlgebra.mem_of_mul_eq_algebraMap` for the $`\mathbb{Z}/2`-grading, where
$`i + i = 0`. -/
theorem mem_evenOdd_of_mul_eq_algebraMap {i : ZMod 2} {a b : CliffordAlgebra Q} {f : R}
    (ha : a ∈ evenOdd Q i) (hb : f • b = b) (hab : a * b = algebraMap R _ f)
    (hba : b * a = algebraMap R _ f) : b ∈ evenOdd Q i :=
  TauCeti.GradedAlgebra.mem_of_mul_eq_algebraMap (evenOdd Q)
    ((by decide : ∀ j : ZMod 2, j + j = 0) i) ha hb hab hba

end CliffordAlgebra

namespace Module.Basis

variable {R : Type u} {M : Type v} {I : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I]

/-- *An exterior coordinate-basis vector is homogeneous of degree its number of coordinates.* -/
@[simp] theorem exteriorAlgebra_mem_evenOdd_card (b : Module.Basis I R M) (s : Finset I) :
    b.ExteriorAlgebra s ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (s.card : ZMod 2) := by
  rw [CliffordAlgebra.evenOdd]
  refine Submodule.mem_iSup_of_mem ⟨s.card, rfl⟩ ?_
  have h := (b.exteriorPower s.card
    (⟨s, rfl⟩ : Set.powersetCard I s.card)).property
  rw [← ExteriorAlgebra.basis_eq_coe_basis] at h
  exact h

/-- *An exterior coordinate-basis vector is homogeneous of exactly one degree*: it lies in the
graded piece {lean}`i` precisely when {lean}`i` is the parity of its number of coordinates. -/
@[simp]
theorem exteriorAlgebra_mem_evenOdd_iff [Nontrivial R] (b : Module.Basis I R M) (s : Finset I)
    (i : ZMod 2) :
    b.ExteriorAlgebra s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      (s.card : ZMod 2) = i := by
  refine ⟨fun hmem => ?_, fun h => h ▸ b.exteriorAlgebra_mem_evenOdd_card s⟩
  by_contra hne
  have hcard := b.exteriorAlgebra_mem_evenOdd_card s
  have hpair : ∀ c d : ZMod 2, c ≠ d → (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) := by decide
  have hsplit := hpair _ _ hne
  have hbot : b.ExteriorAlgebra s ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 ⊓
        CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1 := by
    rcases hsplit with ⟨hc, hi⟩ | ⟨hc, hi⟩
    · exact ⟨hc ▸ hcard, hi ▸ hmem⟩
    · exact ⟨hi ▸ hmem, hc ▸ hcard⟩
  rw [(CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm R M))).inf_eq_bot,
    Submodule.mem_bot] at hbot
  exact b.ExteriorAlgebra.ne_zero s hbot

/-- *An exterior element with no coordinates of the other parity is homogeneous*: if its coordinate
in the exterior coordinate basis vanishes at every index set whose cardinality is not {lean}`j`
modulo $`2`, it lies in the parity-{lean}`j` part of the Clifford algebra of the zero form. -/
private theorem mem_evenOdd_of_exteriorAlgebra_repr_eq_zero (b : Module.Basis I R M) {j : ZMod 2}
    {y : _root_.ExteriorAlgebra R M}
    (hy : ∀ t : Finset I, (t.card : ZMod 2) ≠ j → b.ExteriorAlgebra.repr y t = 0) :
    y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) j := by
  classical
  rw [← b.ExteriorAlgebra.linearCombination_repr y, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
  have hs' : (s.card : ZMod 2) = j := by_contra fun h ↦ Finsupp.mem_support_iff.1 hs (hy s h)
  exact hs' ▸ b.exteriorAlgebra_mem_evenOdd_card s

/-- *An exterior element is homogeneous of parity {lean}`i` exactly when it has no coordinates of
the other parity*: its coordinate in the exterior coordinate basis vanishes at every index set whose
cardinality has the other parity. -/
theorem mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero (b : Module.Basis I R M) {i : ZMod 2}
    {x : _root_.ExteriorAlgebra R M} :
    x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      ∀ t : Finset I, (t.card : ZMod 2) ≠ i → b.ExteriorAlgebra.repr x t = 0 := by
  classical
  refine ⟨fun hx t ht ↦ ?_, mem_evenOdd_of_exteriorAlgebra_repr_eq_zero b⟩
  -- `y` is the part of `x` of the parity opposite to `i`; it is homogeneous of both parities.
  let y := b.ExteriorAlgebra.repr.symm
    ((b.ExteriorAlgebra.repr x).filter fun s ↦ (s.card : ZMod 2) ≠ i)
  have hrepr (s : Finset I) : b.ExteriorAlgebra.repr y s =
      if (s.card : ZMod 2) ≠ i then b.ExteriorAlgebra.repr x s else 0 := by
    simp only [y, LinearEquiv.apply_symm_apply, Finsupp.filter_apply]
  have hflip : ∀ c d : ZMod 2, c ≠ d + 1 → c = d := by decide
  have hy₁ : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (i + 1) :=
    mem_evenOdd_of_exteriorAlgebra_repr_eq_zero b fun s hs ↦ by
      rw [hrepr, ite_eq_right (not_not.2 (hflip _ _ hs))]
  have hy₀ : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i := by
    have hrest : x - y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i :=
      mem_evenOdd_of_exteriorAlgebra_repr_eq_zero b fun s hs ↦ by
        rw [map_sub, sub_apply, hrepr, ite_eq_left hs, sub_self]
    simpa using Submodule.sub_mem _ hx hrest
  have hdisj : Disjoint (CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i)
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (i + 1)) := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
    · exact (CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)).disjoint
    · exact (CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)).disjoint.symm
  have hy : y = 0 := (Submodule.disjoint_def.1 hdisj) y hy₀ hy₁
  have hcoord := hrepr t
  rw [hy, ite_eq_left ht, map_zero, FunLike.coe_zero, Pi.zero_apply] at hcoord
  exact hcoord.symm

end Module.Basis
