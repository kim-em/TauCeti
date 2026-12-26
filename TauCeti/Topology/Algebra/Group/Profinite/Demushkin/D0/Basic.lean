/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard dyadic Demushkin presentation $`D_0 = \langle A, S, Y \mid A^2S^4(S,Y)\rangle`

This file defines the pro-$`2` group $`D_0`, presented on three generators $`A, S, Y` by the single
relator $`A^2S^4(S,Y)`, where $`(x, y) = x^{-1}y^{-1}xy` is Labute's commutator convention. In
Labute's classification of Demushkin groups with $`q = 2` and odd rank, $`D_0` is the normal form of
rank $`3` with $`f = 2`; it is the abstract group that the local theory identifies with the maximal
pro-$`2` quotient of the absolute Galois group of $`\mathbb{Q}_2`. The name $`D_0`, the marked
generators $`A, S, Y` and the relator $`A^2S^4[S,Y]` follow Roe–Turturean, §3.1, equation (3.1),
whose commutator convention is the same. Neither that identification nor the Demushkin property
itself is established here.

What is established is that the presentation is not vacuous. The map on the free pro-$`2` group
sending $`A \mapsto 0`, $`S \mapsto 1`, $`Y \mapsto 0` in $`\mathbb{Z}/2` kills the relator, because
the commutator dies in an abelian group and $`2 \cdot 0 + 4 \cdot 1 = 0`, so it descends to a
continuous surjection $`D_0 \twoheadrightarrow \mathbb{Z}/2`. Hence $`D_0` is nontrivial: the marked
generator $`S` is not the identity. The marked generators topologically generate $`D_0`, so $`D_0`
is topologically finitely generated, and a continuous homomorphism out of $`D_0` is determined by
its values on $`A`, $`S` and $`Y`.

The presentation is moreover minimal: the relator is a product of two squares and a commutator,
so it lies in the Frattini subgroup of the free pro-$`2` group on three generators, and therefore
$`D_0` has topological generator rank exactly $`3`. This is the rank $`n = 3` of the Demushkin
invariants of $`D_0`: the relator is the $`q = 2`, odd-rank normal-form word
{name}`TauCeti.demushkinWordTwoOdd` with $`n = 3` and $`f = 2`.

## Main definitions

* {forward}`TauCeti.d0Relator`: the relator $`A^2S^4(S,Y)` in the free pro-$`2` group on
  {lean}`Fin 3`.
* {forward}`TauCeti.demushkinD0`: the presented pro-$`2` group $`D_0`.
* {forward}`TauCeti.d0A`, {forward}`TauCeti.d0S`, {forward}`TauCeti.d0Y`: its marked generators.
* {forward}`TauCeti.d0Lift`: the continuous homomorphism $`D_0 \to P` determined by three elements
  of a pro-$`2` group $`P` satisfying the relation $`a^2s^4(s,y) = 1`.
* {forward}`TauCeti.d0FreeCharacter`: the character $`A \mapsto 0`, $`S \mapsto 1`, $`Y \mapsto 0`
  of the free pro-$`2` group.
* {forward}`TauCeti.d0Character`: the induced character $`D_0 \to \mathbb{Z}/2`.

## Main results

* {forward}`TauCeti.d0Relator_eq_demushkinWordTwoOdd`: the relator is the odd-rank normal-form word
  at $`n = 3`, $`f = 2`.
* {forward}`TauCeti.d0_relation`: the marked generators satisfy $`A^2S^4(S,Y) = 1`.
* {forward}`TauCeti.d0_hom_ext`: a continuous homomorphism out of $`D_0` is determined by its values
  on $`A`, $`S` and $`Y`.
* {forward}`TauCeti.d0FreeCharacter_d0Relator`: the character kills the relator.
* {forward}`TauCeti.d0Character_surjective`: the induced character $`D_0 \to \mathbb{Z}/2` is
  surjective.
* {forward}`TauCeti.d0S_ne_one` and the {forward_lean (ns := TauCeti)}`Nontrivial demushkinD0`
  instance: $`D_0` is nontrivial.
* {forward}`TauCeti.d0_topologicallyGenerates`: $`A`, $`S`, $`Y` topologically generate $`D_0`.
* {forward}`TauCeti.isTopologicallyFinitelyGenerated_demushkinD0`: $`D_0` is topologically finitely
  generated.
* {forward}`TauCeti.d0Relator_mem_proPFrattini`: the relator lies in the Frattini subgroup of the
  free pro-$`2` group, so the presentation of $`D_0` is minimal.
* {forward}`TauCeti.topologicalGeneratorRankNat_demushkinD0`: $`D_0` has topological generator rank
  $`3`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III, §9.
* D. Roe, D. Turturean, _A Presentation of the Absolute Galois Group of ℚ₂_, preprint (2026),
  §3.1, {url}`https://roed314.github.io/gq2/`.
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.5.
-/

public section

namespace TauCeti

/-- The dyadic Demushkin relator $`A^2S^4(S,Y)` in the free pro-$`2` group on the three generators
$`A` = {lean}`(freeProP.of 0 : freeProP 2 (Fin 3))`, $`S` =
{lean}`(freeProP.of 1 : freeProP 2 (Fin 3))`, $`Y` = {lean}`(freeProP.of 2 : freeProP 2 (Fin 3))`,
written in Labute's commutator convention $`(x, y) = x^{-1}y^{-1}xy`. -/
noncomputable def d0Relator : freeProP 2 (Fin 3) :=
  freeProP.of 0 ^ 2 * freeProP.of 1 ^ 4 *
    ((freeProP.of 1)⁻¹ * (freeProP.of 2)⁻¹ * freeProP.of 1 * freeProP.of 2)

/-- The relator $`A^2S^4(S,Y)`, written out on the free generators. -/
theorem d0Relator_def :
    d0Relator = freeProP.of 0 ^ 2 * freeProP.of 1 ^ 4 *
      ((freeProP.of 1)⁻¹ * (freeProP.of 2)⁻¹ * freeProP.of 1 * freeProP.of 2) :=
  (rfl)

/-- The relator $`A^2S^4(S,Y)` is the $`q = 2`, $`n` odd normal-form word with $`n = 3` and
$`f = 2`, read on the free generators. -/
theorem d0Relator_eq_demushkinWordTwoOdd :
    d0Relator = demushkinWordTwoOdd 2 3 (freeProPGen 2 3) := by
  simp [d0Relator_def, demushkinWordTwoOdd_def, labuteComm_def, freeProPGen_of_lt, List.range_succ]

/-- *$`D_0 = \langle A, S, Y \mid A^2S^4(S,Y)\rangle`*, the standard dyadic one-relator pro-$`2`
group, presented on three generators by the single relator {name}`d0Relator`. -/
noncomputable abbrev demushkinD0 : Type := presentedProP 2 (Fin 3) {d0Relator}

/-- Closedness of the defining normal subgroup, for the quotient topology instances. -/
instance isClosed_d0_definingSubgroup :
    IsClosed ((Subgroup.normalClosure {d0Relator}).topologicalClosure :
      Set (freeProP 2 (Fin 3))) :=
  Subgroup.isClosed_topologicalClosure _

/-- The marked generator $`A` of $`D_0`, the image of the first free pro-$`2` generator. -/
noncomputable def d0A : demushkinD0 := presentedProP.of 2 {d0Relator} 0

/-- The marked generator $`S` of $`D_0`, the image of the second free pro-$`2` generator. -/
noncomputable def d0S : demushkinD0 := presentedProP.of 2 {d0Relator} 1

/-- The marked generator $`Y` of $`D_0`, the image of the third free pro-$`2` generator. -/
noncomputable def d0Y : demushkinD0 := presentedProP.of 2 {d0Relator} 2

/-- The first canonical generator of the presented group $`D_0` is $`A`. -/
@[simp]
theorem presentedProP_of_d0Relator_zero : presentedProP.of 2 {d0Relator} 0 = d0A :=
  (rfl)

/-- The second canonical generator of the presented group $`D_0` is $`S`. -/
@[simp]
theorem presentedProP_of_d0Relator_one : presentedProP.of 2 {d0Relator} 1 = d0S :=
  (rfl)

/-- The third canonical generator of the presented group $`D_0` is $`Y`. -/
@[simp]
theorem presentedProP_of_d0Relator_two : presentedProP.of 2 {d0Relator} 2 = d0Y :=
  (rfl)

/-- The set of canonical generators of $`D_0` is $`\{A, S, Y\}`. -/
theorem range_presentedProP_of_d0Relator :
    Set.range (presentedProP.of 2 {d0Relator}) = {d0A, d0S, d0Y} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]

/-- The marked generators of $`D_0` satisfy the defining relation $`A^2S^4(S,Y) = 1`. -/
@[simp]
theorem d0_relation : d0A ^ 2 * d0S ^ 4 * (d0S⁻¹ * d0Y⁻¹ * d0S * d0Y) = 1 := by
  have h := presentedProP.mk_relator (rels := {d0Relator})
    (freeProP.of 0 ^ 2 * freeProP.of 1 ^ 4 *
      ((freeProP.of 1)⁻¹ * (freeProP.of 2)⁻¹ * freeProP.of 1 * freeProP.of 2))
    (Set.mem_singleton_iff.mpr (by rw [d0Relator]))
  simpa only [map_mul, map_pow, map_inv, presentedProP.mk_of, presentedProP_of_d0Relator_zero,
    presentedProP_of_d0Relator_one, presentedProP_of_d0Relator_two] using h

section Lift

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] (hP : IsProP 2 P) (a s y : P)
  (h : a ^ 2 * s ^ 4 * (s⁻¹ * y⁻¹ * s * y) = 1)

/-- *The universal property of $`D_0`*: three elements $`a, s, y` of a pro-$`2` group {lean}`P`
satisfying $`a^2s^4(s,y) = 1` determine a continuous homomorphism $`D_0 \to P` with $`A \mapsto a`,
$`S \mapsto s`, $`Y \mapsto y`. -/
noncomputable def d0Lift : demushkinD0 →ₜ* P :=
  presentedProP.lift (freeProP.lift hP ![a, s, y]) fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr]
    simpa [d0Relator] using h

/-- {name}`d0Lift` sends $`A` to {lean}`a`. -/
@[simp]
theorem d0Lift_d0A : d0Lift hP a s y h d0A = a :=
  (presentedProP.lift_of _ _ 0).trans (freeProP.lift_of hP _ 0)

/-- {name}`d0Lift` sends $`S` to {lean}`s`. -/
@[simp]
theorem d0Lift_d0S : d0Lift hP a s y h d0S = s :=
  (presentedProP.lift_of _ _ 1).trans (freeProP.lift_of hP _ 1)

/-- {name}`d0Lift` sends $`Y` to {lean}`y`. -/
@[simp]
theorem d0Lift_d0Y : d0Lift hP a s y h d0Y = y :=
  (presentedProP.lift_of _ _ 2).trans (freeProP.lift_of hP _ 2)

end Lift

/-- Two continuous homomorphisms out of $`D_0` into a Hausdorff group that agree on the marked
generators $`A`, $`S`, $`Y` are equal. -/
@[ext]
theorem d0_hom_ext {Q : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q]
    {φ ψ : demushkinD0 →ₜ* Q} (hA : φ d0A = ψ d0A) (hS : φ d0S = ψ d0S) (hY : φ d0Y = ψ d0Y) :
    φ = ψ :=
  presentedProP.hom_ext_of fun i ↦ by fin_cases i <;> assumption

/-- The character of the free pro-$`2` group on $`A, S, Y` with values $`A \mapsto 0`,
$`S \mapsto 1`, $`Y \mapsto 0` in $`\mathbb{Z}/2`, written multiplicatively. It is the map that
exhibits $`D_0` as nontrivial. -/
noncomputable def d0FreeCharacter : freeProP 2 (Fin 3) →ₜ* Multiplicative (ZMod 2) :=
  freeProP.lift (isProP_multiplicative_zmod_pow 2 1) ![1, Multiplicative.ofAdd 1, 1]

/-- The values of {name}`d0FreeCharacter` on the free generators. -/
@[simp]
theorem d0FreeCharacter_of (i : Fin 3) :
    d0FreeCharacter (freeProP.of i) = ![1, Multiplicative.ofAdd 1, 1] i :=
  freeProP.lift_of _ _ i

/-- {name}`d0FreeCharacter` kills the relator $`A^2S^4(S,Y)`: the commutator dies in the abelian
group $`\mathbb{Z}/2`, and $`2 \cdot 0 + 4 \cdot 1 = 0`. -/
@[simp]
theorem d0FreeCharacter_d0Relator : d0FreeCharacter d0Relator = 1 := by
  simp only [d0Relator, map_mul, map_pow, map_inv, d0FreeCharacter_of, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  decide

/-- {name}`d0FreeCharacter` is surjective, because $`S` already hits the generator of
$`\mathbb{Z}/2`. -/
theorem d0FreeCharacter_surjective : Function.Surjective d0FreeCharacter := by
  intro x
  rcases (by decide : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1) x with
    rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨freeProP.of 1, by simp⟩

/-- The character $`D_0 \to \mathbb{Z}/2` with values $`A \mapsto 0`, $`S \mapsto 1`,
$`Y \mapsto 0`, induced by {name}`d0FreeCharacter`. -/
noncomputable def d0Character : demushkinD0 →ₜ* Multiplicative (ZMod 2) :=
  presentedProP.lift d0FreeCharacter fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr, d0FreeCharacter_d0Relator]

/-- {name}`d0Character` is the descent of {name}`d0FreeCharacter` along the presentation map. -/
@[simp]
theorem d0Character_comp_mk :
    d0Character.comp (presentedProP.mk 2 {d0Relator}) = d0FreeCharacter :=
  presentedProP.lift_comp_mk _ _

/-- {name}`d0Character` agrees with {name}`d0FreeCharacter` on the image of the free pro-$`2` group.
-/
@[simp]
theorem d0Character_mk (x : freeProP 2 (Fin 3)) :
    d0Character (presentedProP.mk 2 {d0Relator} x) = d0FreeCharacter x :=
  DFunLike.congr_fun d0Character_comp_mk x

/-- {name}`d0Character` vanishes on $`A`. -/
@[simp]
theorem d0Character_d0A : d0Character d0A = 1 := by
  rw [d0A, ← presentedProP.mk_of, d0Character_mk, d0FreeCharacter_of]
  simp

/-- {name}`d0Character` takes $`S` to the generator of $`\mathbb{Z}/2`. -/
@[simp]
theorem d0Character_d0S : d0Character d0S = Multiplicative.ofAdd 1 := by
  rw [d0S, ← presentedProP.mk_of, d0Character_mk, d0FreeCharacter_of]
  simp

/-- {name}`d0Character` vanishes on $`Y`. -/
@[simp]
theorem d0Character_d0Y : d0Character d0Y = 1 := by
  rw [d0Y, ← presentedProP.mk_of, d0Character_mk, d0FreeCharacter_of]
  simp

/-- The induced character $`D_0 \twoheadrightarrow \mathbb{Z}/2` is surjective. -/
theorem d0Character_surjective : Function.Surjective d0Character := by
  refine Function.Surjective.of_comp (g := ⇑(presentedProP.mk 2 {d0Relator})) ?_
  rw [← ContinuousMonoidHom.coe_comp, d0Character_comp_mk]
  exact d0FreeCharacter_surjective

/-- The marked generator $`S` of $`D_0` is not the identity: it maps to the generator of
$`\mathbb{Z}/2`. -/
theorem d0S_ne_one : d0S ≠ 1 := fun h ↦ by
  have := d0Character_d0S
  rw [h, map_one] at this
  exact absurd this (by decide)

/-- *$`D_0` is nontrivial*: the presentation $`\langle A, S, Y \mid A^2S^4(S,Y)\rangle` does not
collapse. -/
instance : Nontrivial demushkinD0 := nontrivial_of_ne d0S 1 d0S_ne_one

/-- $`D_0` is a pro-$`2` group. -/
theorem isProP_demushkinD0 : IsProP 2 demushkinD0 :=
  presentedProP.isProP 2 (Fin 3) {d0Relator}

/-- The marked generators $`A`, $`S`, $`Y` topologically generate $`D_0`. -/
theorem d0_topologicallyGenerates :
    (Subgroup.closure ({d0A, d0S, d0Y} : Set demushkinD0)).topologicalClosure = ⊤ := by
  rw [← range_presentedProP_of_d0Relator]
  exact presentedProP.topologicalClosure_closure_range_of_eq_top

/-- $`D_0` is topologically finitely generated, by its three marked generators. -/
theorem isTopologicallyFinitelyGenerated_demushkinD0 :
    IsTopologicallyFinitelyGenerated demushkinD0 :=
  (Set.toFinite {d0A, d0S, d0Y}).isTopologicallyFinitelyGenerated d0_topologicallyGenerates

/-- The relator $`A^2S^4(S,Y)` lies in the Frattini subgroup of the free pro-$`2` group on three
generators, being the $`q = 2`, $`n` odd normal-form word with $`f = 2 \ge 1`. -/
theorem d0Relator_mem_proPFrattini : d0Relator ∈ proPFrattini 2 (freeProP 2 (Fin 3)) := by
  rw [d0Relator_eq_demushkinWordTwoOdd]
  exact demushkinWordTwoOdd_mem_proPFrattini two_pos 3 _

/-- *$`D_0` has topological generator rank $`3`*: its presentation on $`A`, $`S`, $`Y` is minimal,
because the relator lies in the Frattini subgroup of the free pro-$`2` group. -/
@[simp]
theorem topologicalGeneratorRankNat_demushkinD0 :
    topologicalGeneratorRankNat demushkinD0 isTopologicallyFinitelyGenerated_demushkinD0 = 3 := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff {d0Relator}).mpr
    (Set.singleton_subset_iff.mpr d0Relator_mem_proPFrattini)

end TauCeti
