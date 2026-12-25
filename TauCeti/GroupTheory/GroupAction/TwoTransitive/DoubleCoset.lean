/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Orbits
import scripts.DocRoles

set_option doc.verso true

/-!
# Double cosets and double transitivity on cosets

Let $`H` be a subgroup of a group $`G`. The orbits of the stabilizer $`H` of the coset $`H` on
$`G / H` are the images of the double cosets $`H g H`, so $`G` is doubly transitive on $`G / H`
exactly when the elements outside $`H` form a single double coset: any two $`g, g' \notin H` satisfy
$`g' = h_1 \cdot g \cdot h_2` with $`h_1, h_2 \in H`, or equivalently $`G = H \cup H g H` for every
$`g \notin H`.

This is how the doubly transitive actions of the groups of Lie rank one ($`\operatorname{SL}_2(q)`,
the unitary groups $`\operatorname{SU}_3(q)`, the Suzuki and the Ree groups) are recognised from
their Bruhat decompositions. Tits's rank-one criterion refines it. Let $`U \le B` be subgroups and
$`n \notin B` an element with $`G = B \cup U n B`. Then $`G` is doubly transitive on $`G / B`, and
$`U` is transitive on the cosets other than $`B`: they form the $`U`-orbit of the coset $`n B`. If
moreover the factor $`u` of a product $`u \cdot n \cdot b` with $`u \in U`, $`b \in B` is unique,
then $`U` is regular on these cosets, and $`G / B` has {forward_lean}`1 + Nat.card U` elements when
$`U` is finite.

## Main results

* {forward}`Subgroup.isMultiplyPretransitive_two_quotient_iff`: $`G` is doubly transitive on
  $`G / H` if and only if any two elements outside $`H` lie in one double coset of $`H`.
* {forward}`Subgroup.isMultiplyPretransitive_two_quotient_iff_union_doubleCoset_eq_univ`: the same,
  as $`G = H \cup H g H` for every $`g \notin H`.
* {forward}`Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset`: a
  decomposition $`G = B \cup U n B` with $`U \le B` makes $`G` doubly transitive on $`G / B`.
* {forward}`Subgroup.orbit_mk_eq_compl_of_mem_or_mem_doubleCoset`: the cosets other than $`B` form
  the $`U`-orbit of $`n B`.
* {forward}`Subgroup.existsUnique_smul_eq_of_mem_or_mem_doubleCoset`: with unique factors $`u`, the
  group $`U` is regular on the cosets other than $`B`.
* {forward}`Subgroup.natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset`: in that case
  $`|G / B| = 1 + |U|` for finite $`U`.
* {forward}`Subgroup.mem_or_mem_doubleCoset_inv_of_mem_or_mem_doubleCoset`: a decomposition
  $`G = B \cup B n U` gives $`G = B \cup U n^{-1} B`.

## References

* J. Tits, _Les groupes simples de Suzuki et de Ree_, Séminaire Bourbaki 210 (1960), §2, after
  Théorème 3.
-/

public section

open MulAction

namespace Subgroup

variable {G : Type*} [Group G]

/-- *The double coset criterion.* {lean}`G` is doubly transitive on the left cosets of {lean}`H` if
and only if any two elements $`g, g'` outside {lean}`H` lie in the same double coset of {lean}`H`,
that is, $`g' = h_1 \cdot g \cdot h_2` for some $`h_1, h_2 \in H`. -/
theorem isMultiplyPretransitive_two_quotient_iff (H : Subgroup G) :
    IsMultiplyPretransitive G (G ⧸ H) 2 ↔
      ∀ g g' : G, g ∉ H → g' ∉ H → ∃ h₁ ∈ H, ∃ h₂ ∈ H, g' = h₁ * g * h₂ := by
  rw [is_two_pretransitive_iff]
  constructor
  · intro h2 g g' hg hg'
    -- Carry the pair of cosets `(H, g H)` to `(H, g' H)`.
    have hne : ((1 : G) : G ⧸ H) ≠ (g : G ⧸ H) := by
      simpa [eq_comm, QuotientGroup.eq] using hg
    have hne' : ((1 : G) : G ⧸ H) ≠ (g' : G ⧸ H) := by
      simpa [eq_comm, QuotientGroup.eq] using hg'
    obtain ⟨x, hx₁, hx₂⟩ := h2 hne hne'
    exact ⟨x, by simpa [QuotientGroup.eq] using hx₁, (x * g)⁻¹ * g',
      by simpa [QuotientGroup.eq] using hx₂, by group⟩
  · intro hH a b c d hab hcd
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    induction c using QuotientGroup.induction_on with | H z => ?_
    induction d using QuotientGroup.induction_on with | H w => ?_
    rw [Ne, QuotientGroup.eq] at hab hcd
    obtain ⟨h₁, hh₁, h₂, hh₂, he⟩ := hH _ _ hab hcd
    -- The element `z h₁ x⁻¹` carries `x H` to `z H` and `y H` to `z (z⁻¹ w) H = w H`.
    refine ⟨z * h₁ * x⁻¹, by simpa [QuotientGroup.eq, mul_assoc] using hh₁, ?_⟩
    have hw : w = z * (h₁ * (x⁻¹ * y) * h₂) := by rw [← he]; group
    rw [hw]
    simpa [QuotientGroup.eq, mul_assoc] using hh₂

/-- *The double coset criterion*, in terms of double cosets: {lean}`G` is doubly transitive on the
left cosets of {lean}`H` if and only if $`G = H \cup H g H` for every $`g \notin H`. -/
theorem isMultiplyPretransitive_two_quotient_iff_union_doubleCoset_eq_univ (H : Subgroup G) :
    IsMultiplyPretransitive G (G ⧸ H) 2 ↔
      ∀ g ∉ H, (H : Set G) ∪ DoubleCoset.doubleCoset g (H : Set G) H = Set.univ := by
  simp only [isMultiplyPretransitive_two_quotient_iff, Set.eq_univ_iff_forall, Set.mem_union,
    SetLike.mem_coe, DoubleCoset.mem_doubleCoset]
  exact ⟨fun h g hg g' ↦ (em (g' ∈ H)).imp_right (h g g' hg),
    fun h g g' hg hg' ↦ (h g hg g').resolve_left hg'⟩

variable {B U : Subgroup G} {n : G}

/-- *Tits's rank-one criterion, transitivity.* If $`U \le B` and every element of {lean}`G` lies in
{lean}`B` or in $`U n B`, then {lean}`G` is doubly transitive on the left cosets of {lean}`B`. -/
theorem isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset (hUB : U ≤ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B) :
    IsMultiplyPretransitive G (G ⧸ B) 2 := by
  rw [isMultiplyPretransitive_two_quotient_iff]
  intro g g' hg hg'
  obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((h g).resolve_left hg)
  obtain ⟨u', hu', b', hb', rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((h g').resolve_left hg')
  exact ⟨u' * u⁻¹, mul_mem (hUB hu') (inv_mem (hUB hu)), b⁻¹ * b', mul_mem (inv_mem hb) hb',
    by group⟩

/-- *Tits's rank-one criterion, the orbit of {lean}`U`.* If $`U \le B`, $`n \notin B` and every
element of {lean}`G` lies in {lean}`B` or in $`U n B`, then the cosets other than {lean}`B` form the
{lean}`U`-orbit of $`n B`. -/
theorem orbit_mk_eq_compl_of_mem_or_mem_doubleCoset (hUB : U ≤ B) (hn : n ∉ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B) :
    orbit U (n : G ⧸ B) = {((1 : G) : G ⧸ B)}ᶜ := by
  ext x
  induction x using QuotientGroup.induction_on with | H g => ?_
  have hcompl : (g : G ⧸ B) ∈ ({((1 : G) : G ⧸ B)}ᶜ : Set (G ⧸ B)) ↔ g ∉ B := by
    simp [QuotientGroup.eq]
  rw [hcompl, ← TauCeti.mem_doubleCoset_iff_mk_mem_orbit]
  refine ⟨fun hg hgB ↦ hn ?_, (h g).resolve_left⟩
  obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  simpa [mul_assoc] using mul_mem (inv_mem (hUB hu)) (mul_mem hgB (inv_mem hb))

/-- If the factor $`u` of a product $`u \cdot n \cdot b` with $`u \in U`, $`b \in B` is unique, then
{lean}`U` acts freely on the coset $`n B`. -/
private theorem injective_smul_mk_of_unique_factor
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u') :
    Function.Injective fun u : U ↦ u • (n : G ⧸ B) := by
  intro u u' huu'
  replace huu' : ((u : G) * n)⁻¹ * (u' * n) ∈ B := by
    simpa [Subgroup.smul_def, QuotientGroup.eq] using huu'
  refine Subtype.ext (huniq _ u.property _ u'.property _ huu' 1 B.one_mem ?_)
  group

/-- *Tits's rank-one criterion, regularity.* Suppose that $`U \le B`, $`n \notin B`, every element
of {lean}`G` lies in {lean}`B` or in $`U n B`, and the factor $`u` of a product $`u \cdot n \cdot b`
with $`u \in U`, $`b \in B` is unique. Then {lean}`U` is regular on the cosets other than {lean}`B`.
-/
theorem existsUnique_smul_eq_of_mem_or_mem_doubleCoset (hUB : U ≤ B) (hn : n ∉ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B)
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u')
    {x y : G ⧸ B} (hx : x ≠ ((1 : G) : G ⧸ B)) (hy : y ≠ ((1 : G) : G ⧸ B)) :
    ∃! u : U, u • x = y := by
  have horbit := orbit_mk_eq_compl_of_mem_or_mem_doubleCoset hUB hn h
  obtain ⟨v, rfl⟩ : x ∈ orbit U (n : G ⧸ B) := horbit ▸ hx
  obtain ⟨w, rfl⟩ : y ∈ orbit U (n : G ⧸ B) := horbit ▸ hy
  refine ⟨w * v⁻¹, by simp [mul_smul], fun u hu ↦ ?_⟩
  dsimp only at hu
  rw [← mul_smul] at hu
  simpa using congrArg (· * v⁻¹) (injective_smul_mk_of_unique_factor huniq hu)

/-- *Tits's rank-one criterion, the number of points.* Suppose that $`U \le B`, $`n \notin B`, every
element of {lean}`G` lies in {lean}`B` or in $`U n B`, and the factor $`u` of a product
$`u \cdot n \cdot b` with $`u \in U`, $`b \in B` is unique. If {lean}`U` is finite, then $`G / B`
has {lean}`1 + Nat.card U` elements. -/
theorem natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset [Finite U] (hUB : U ≤ B)
    (hn : n ∉ B) (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B)
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u') :
    Nat.card (G ⧸ B) = 1 + Nat.card U := by
  classical
  have horbit := orbit_mk_eq_compl_of_mem_or_mem_doubleCoset hUB hn h
  -- `u ↦ u n B` is a bijection from `U` onto the cosets other than `B`.
  let e : U ≃ {x : G ⧸ B // x ≠ ((1 : G) : G ⧸ B)} :=
    Equiv.ofBijective (fun u ↦ ⟨u • (n : G ⧸ B), by
        rw [← Set.mem_compl_singleton_iff, ← horbit]
        exact mem_orbit (n : G ⧸ B) u⟩)
      ⟨fun u u' huu' ↦ injective_smul_mk_of_unique_factor huniq (congrArg Subtype.val huu'),
        fun ⟨x, hx⟩ ↦ by
          obtain ⟨u, rfl⟩ : x ∈ orbit U (n : G ⧸ B) := horbit ▸ hx
          exact ⟨u, rfl⟩⟩
  have : Finite {x : G ⧸ B // x ≠ ((1 : G) : G ⧸ B)} := Finite.of_equiv U e
  rw [← Nat.card_congr (Equiv.optionSubtypeNe ((1 : G) : G ⧸ B)), Finite.card_option,
    ← Nat.card_congr e, add_comm]

/-- A decomposition $`G = B \cup B n U` gives $`G = B \cup U n^{-1} B`, by inversion. This turns a
Bruhat decomposition with the factor from {lean}`U` on the right into the form used by the rank-one
criterion. -/
theorem mem_or_mem_doubleCoset_inv_of_mem_or_mem_doubleCoset
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (B : Set G) U) (g : G) :
    g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n⁻¹ (U : Set G) B := by
  rw [← DoubleCoset.inv_mem_doubleCoset_inv_iff, inv_inv]
  simpa using h g⁻¹

end Subgroup
