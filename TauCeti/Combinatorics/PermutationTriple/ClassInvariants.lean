/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PermutationTriple.AutomorphismOrder
public import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
public import TauCeti.Combinatorics.PermutationTriple.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of isomorphism classes of permutation triples

Descends {forward_lean (ns := TauCeti.PermutationTriple.IsoClass.IsRegular)}`cycleData`,
{forward_lean (ns := TauCeti.PermutationTriple.IsoClass.IsRegular)}`unorderedCycleData`,
{forward_lean (ns := TauCeti.PermutationTriple.IsoClass.IsRegular)}`cycleCounts`,
{forward_lean (ns := TauCeti.PermutationTriple.IsoClass.IsRegular)}`eulerChar`,
{forward_lean (ns := TauCeti.PermutationTriple.IsoClass.IsRegular)}`genus`, and {name}`IsRegular` to
{forward_lean}`TauCeti.PermutationTriple.IsoClass n` and
{forward_lean}`TauCeti.ConnectedIsoClass n`, proves
{forward (full := TauCeti.ConnectedIsoClass.eulerChar_le_two)}`ConnectedIsoClass.eulerChar_le_two`,
{forward (full := TauCeti.ConnectedIsoClass.two_sub_two_mul_genus)}`two_sub_two_mul_genus`, and
{forward (full := TauCeti.ConnectedIsoClass.isRegular_iff_automorphismOrder)}`isRegular_iff_automorphismOrder`,
and feeds the branched-cover, Belyi-pair, and dessin comparisons.

## References

* S. K. Lando and A. K. Zvonkin, _Graphs on Surfaces and Their Applications_, EMS 141, Springer,
  2004, Chapter 1.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMSST 79, Cambridge University Press, 2012, §4.2.
-/

public section

namespace TauCeti.PermutationTriple.IsoClass

variable {n : ℕ} (c : IsoClass n) (t : PermutationTriple n)

/-- The ordered full cycle partitions $`(\lambda_0, \lambda_1, \lambda_\infty)` of an isomorphism
class of triples. -/
def cycleData : IsoClass n → Multiset ℕ × Multiset ℕ × Multiset ℕ :=
  lift PermutationTriple.cycleData fun _ _ => cycleData_eq_of_equivalent

/-- Evaluating {name}`cycleData` on {lean}`mk t` recovers {lean}`t.cycleData`. -/
@[simp] theorem cycleData_mk : (mk t).cycleData = t.cycleData := lift_mk _ _ t

/-- The unordered multiset of the three full cycle partitions of an isomorphism class. -/
def unorderedCycleData : IsoClass n → Multiset (Multiset ℕ) :=
  lift PermutationTriple.unorderedCycleData fun _ _ => unorderedCycleData_eq_of_equivalent

/-- Evaluating {name}`unorderedCycleData` on {lean}`mk t` recovers {lean}`t.unorderedCycleData`. -/
@[simp] theorem unorderedCycleData_mk :
    (mk t).unorderedCycleData = t.unorderedCycleData := lift_mk _ _ t

/-- The unordered cycle data of {lean}`c` is the three-element multiset of entries of
{lean}`c.cycleData`. -/
theorem unorderedCycleData_def :
    c.unorderedCycleData = {c.cycleData.1, c.cycleData.2.1, c.cycleData.2.2} := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simp

/-- The ordered numbers of cycles $`(c_0, c_1, c_\infty)` of an isomorphism class, fixed points
included. -/
noncomputable def cycleCounts : IsoClass n → ℕ × ℕ × ℕ :=
  lift PermutationTriple.cycleCounts fun _ _ => cycleCounts_eq_of_equivalent

/-- Evaluating {name}`cycleCounts` on {lean}`mk t` recovers {lean}`t.cycleCounts`. -/
@[simp] theorem cycleCounts_mk : (mk t).cycleCounts = t.cycleCounts := lift_mk _ _ t

/-- Each entry of {lean}`c.cycleCounts` is the cardinality of the corresponding part of
{lean}`c.cycleData`. -/
theorem cycleCounts_eq_card_cycleData :
    c.cycleCounts = (c.cycleData.1.card, c.cycleData.2.1.card, c.cycleData.2.2.card) := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.cycleCounts_eq_card_cycleData

/-- Each of the three full cycle partitions of {lean}`c` sums to the degree {lean}`n`. -/
theorem sum_cycleData : (c.cycleData.1.sum, c.cycleData.2.1.sum, c.cycleData.2.2.sum) =
    (n, n, n) := by obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.sum_cycleData

/-- The combinatorial Euler characteristic $`c_0 + c_1 + c_\infty - n` of an isomorphism class of
triples. -/
noncomputable def eulerChar : IsoClass n → ℤ :=
  lift PermutationTriple.eulerChar fun _ _ => eulerChar_eq_of_equivalent

/-- Evaluating {name}`eulerChar` on {lean}`mk t` recovers {lean}`t.eulerChar`. -/
@[simp] theorem eulerChar_mk : (mk t).eulerChar = t.eulerChar := lift_mk _ _ t

/-- Expresses {lean}`c.eulerChar` in terms of {lean}`c.cycleCounts` and the degree {lean}`n`. -/
theorem eulerChar_eq_cycleCounts :
    c.eulerChar = (c.cycleCounts.1 : ℤ) + c.cycleCounts.2.1 + c.cycleCounts.2.2 - n := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.eulerChar_eq_cycleCounts

/-- The combinatorial Euler characteristic of any isomorphism class of triples is even. -/
theorem even_eulerChar : Even c.eulerChar := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.even_eulerChar

/-- The combinatorial genus $`\operatorname{toNat}((2 - \chi) / 2)` of an isomorphism class of
triples. -/
noncomputable def genus : IsoClass n → ℕ :=
  lift PermutationTriple.genus fun _ _ => genus_eq_of_equivalent

/-- Evaluating {name}`genus` on {lean}`mk t` recovers {lean}`t.genus`. -/
@[simp] theorem genus_mk : (mk t).genus = t.genus := lift_mk _ _ t

/-- Expresses {lean}`c.genus` in terms of {lean}`c.eulerChar`. -/
theorem genus_def : c.genus = ((2 - c.eulerChar) / 2).toNat := by
  obtain ⟨t, rfl⟩ := mk_surjective c; rw [genus_mk, eulerChar_mk, PermutationTriple.genus_def]

/-- Regularity of an isomorphism class of triples: connected with transitive automorphism group. -/
def IsRegular : IsoClass n → Prop :=
  lift PermutationTriple.IsRegular fun _ _ h => propext (isRegular_iff_of_equivalent h)

/-- Evaluating {name}`IsRegular` on {lean}`mk t` recovers {lean}`t.IsRegular`. -/
@[simp] theorem isRegular_mk : (mk t).IsRegular ↔ t.IsRegular := of_eq (lift_mk _ _ t)

/-- Every regular isomorphism class of permutation triples is connected. -/
theorem IsRegular.isConnected {c : IsoClass n} (hc : c.IsRegular) : c.IsConnected := by
  obtain ⟨t, rfl⟩ := mk_surjective c; exact (isConnected_mk t).2 ((isRegular_mk t).1 hc).isConnected

end TauCeti.PermutationTriple.IsoClass

namespace TauCeti.ConnectedIsoClass

variable {n : ℕ} (c : ConnectedIsoClass n) (t : ConnectedTriple n)

/-- The ordered full cycle partitions $`(\lambda_0, \lambda_1, \lambda_\infty)` of a connected
isomorphism class. -/
def cycleData : Multiset ℕ × Multiset ℕ × Multiset ℕ := c.forget.cycleData

/-- Evaluating {name}`cycleData` on {lean}`mk t` recovers {lean}`t.val.cycleData`. -/
@[simp] theorem cycleData_mk : (mk t).cycleData = t.val.cycleData := by simp [cycleData]

/-- Forgetting connectedness preserves {name}`cycleData`. -/
@[simp] theorem cycleData_forget : c.forget.cycleData = c.cycleData := (rfl)

/-- The unordered multiset of the three full cycle partitions of a connected isomorphism class. -/
def unorderedCycleData : Multiset (Multiset ℕ) := c.forget.unorderedCycleData

/-- Evaluating {name}`unorderedCycleData` on {lean}`mk t` recovers {lean}`t.val.unorderedCycleData`.
-/
@[simp] theorem unorderedCycleData_mk :
    (mk t).unorderedCycleData = t.val.unorderedCycleData := by simp [unorderedCycleData]

/-- Forgetting connectedness preserves {name}`unorderedCycleData`. -/
@[simp] theorem unorderedCycleData_forget :
    c.forget.unorderedCycleData = c.unorderedCycleData := (rfl)

/-- The ordered numbers of cycles $`(c_0, c_1, c_\infty)` of a connected class, fixed points
included. -/
noncomputable def cycleCounts : ℕ × ℕ × ℕ := c.forget.cycleCounts

/-- Evaluating {name}`cycleCounts` on {lean}`mk t` recovers {lean}`t.val.cycleCounts`. -/
@[simp] theorem cycleCounts_mk : (mk t).cycleCounts = t.val.cycleCounts := by simp [cycleCounts]

/-- Forgetting connectedness preserves {name}`cycleCounts`. -/
@[simp] theorem cycleCounts_forget : c.forget.cycleCounts = c.cycleCounts := (rfl)

/-- Each entry of {lean}`c.cycleCounts` is the cardinality of the corresponding part of
{lean}`c.cycleData`. -/
theorem cycleCounts_eq_card_cycleData :
    c.cycleCounts = (c.cycleData.1.card, c.cycleData.2.1.card, c.cycleData.2.2.card) :=
  c.forget.cycleCounts_eq_card_cycleData

/-- Each of the three full cycle partitions of a connected isomorphism class sums to {lean}`n`. -/
theorem sum_cycleData : (c.cycleData.1.sum, c.cycleData.2.1.sum, c.cycleData.2.2.sum) =
    (n, n, n) := c.forget.sum_cycleData

/-- The combinatorial Euler characteristic $`c_0 + c_1 + c_\infty - n` of a connected isomorphism
class. -/
noncomputable def eulerChar : ℤ := c.forget.eulerChar

/-- Evaluating {name}`eulerChar` on {lean}`mk t` recovers {lean}`t.val.eulerChar`. -/
@[simp] theorem eulerChar_mk : (mk t).eulerChar = t.val.eulerChar := by simp [eulerChar]

/-- Forgetting connectedness preserves {name}`eulerChar`. -/
@[simp] theorem eulerChar_forget : c.forget.eulerChar = c.eulerChar := (rfl)

/-- Expresses {lean}`c.eulerChar` in terms of {lean}`c.cycleCounts` and the degree {lean}`n`. -/
theorem eulerChar_eq_cycleCounts :
    c.eulerChar = (c.cycleCounts.1 : ℤ) + c.cycleCounts.2.1 + c.cycleCounts.2.2 - n :=
  c.forget.eulerChar_eq_cycleCounts

/-- The Euler characteristic of a connected isomorphism class is even. -/
theorem even_eulerChar : Even c.eulerChar := c.forget.even_eulerChar

/-- Every connected isomorphism class satisfies the Euler bound $`\chi \le 2`. -/
theorem eulerChar_le_two : c.eulerChar ≤ 2 := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.property.eulerChar_le_two

/-- The combinatorial genus $`(2 - \chi) / 2` of a connected isomorphism class. -/
noncomputable def genus : ℕ := c.forget.genus

/-- Evaluating {name}`genus` on {lean}`mk t` recovers {lean}`t.val.genus`. -/
@[simp] theorem genus_mk : (mk t).genus = t.val.genus := by simp [genus]

/-- Forgetting connectedness preserves {name}`genus`. -/
@[simp] theorem genus_forget : c.forget.genus = c.genus := (rfl)

/-- Expresses {lean}`c.genus` in terms of {lean}`c.eulerChar`. -/
theorem genus_def : c.genus = ((2 - c.eulerChar) / 2).toNat := c.forget.genus_def

/-- Coercing the genus of a connected class to $`\mathbb{Z}` recovers the exact quotient
$`(2 - \chi) / 2`. -/
theorem natCast_genus : (c.genus : ℤ) = (2 - c.eulerChar) / 2 := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.property.natCast_genus

/-- The Euler characteristic of a connected isomorphism class is $`2 - 2 g`. -/
theorem two_sub_two_mul_genus : 2 - 2 * (c.genus : ℤ) = c.eulerChar := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.property.two_sub_two_mul_genus

/-- The unique connected isomorphism class of degree $`1` has genus $`0`. -/
@[simp] theorem genus_of_degree_one (c : ConnectedIsoClass 1) : c.genus = 0 := by
  obtain ⟨t, rfl⟩ := mk_surjective c; simpa using t.val.genus_of_degree_one

/-- Regularity of a connected isomorphism class: transitive automorphism action on the sheets. -/
def IsRegular : Prop := c.forget.IsRegular

/-- Evaluating {name}`IsRegular` on {lean}`mk t` recovers {lean}`t.val.IsRegular`. -/
@[simp] theorem isRegular_mk : (mk t).IsRegular ↔ t.val.IsRegular := by simp [IsRegular]

/-- Forgetting connectedness preserves {name}`IsRegular`. -/
@[simp] theorem isRegular_forget : c.forget.IsRegular ↔ c.IsRegular := Iff.rfl

/-- A connected isomorphism class is regular iff its automorphism group has order {lean}`n`. -/
theorem isRegular_iff_automorphismOrder : c.IsRegular ↔ c.automorphismOrder = n := by
  obtain ⟨t, rfl⟩ := mk_surjective c
  simp [PermutationTriple.isRegular_iff_card_automorphismGroup, t.property]

end TauCeti.ConnectedIsoClass
