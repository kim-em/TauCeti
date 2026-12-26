/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# The prescription property of a character

Let $`G` be a topological group and $`\chi \colon G \to \mathbb{Z}_p^\times` a continuous character,
with twisted coefficient modules $`I(\chi)/p^i`, given by {name}`TauCeti.ZModTwist` applied to
$`\chi` and $`i`, on which $`G` acts by $`g \cdot x = \chi(g) x`. The equivariant reductions
$`I(\chi)/p^i \to I(\chi)/p^j` for $`j \le i` induce maps on continuous cohomology.

A character has the *prescription property* when every reduction
$`H^1(G, I(\chi)/p^i) \to H^1(G, I(\chi)/p)` is surjective: every continuous crossed homomorphism to
$`I(\chi)/p` lifts, modulo principal ones, to a continuous crossed homomorphism to $`I(\chi)/p^i`.
This is Labute's condition on the orientation of a Demushkin group: such a group has exactly one
continuous character with the prescription property, its canonical character (Labute, Thm 4). Here
the property is defined, against the explicit model of continuous cohomology; it holds for every
continuous character of a free pro-$`p` group
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Prescription")}`TauCeti.freeProP.hasPrescriptionProperty`,
in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Prescription`). $`I(\chi)/p` is
{name (full := TauCeti.ZModTwist)}`ZModTwist` applied to χ and 1, the module at $`i = 1`, with
carrier {forward_lean}`ZMod (p ^ 1)`.

The property has two cohomological reformulations (Labute, Prop. 6), both read off the long exact
sequences of the short exact sequences $`0 \to I(\chi)/p^i \to I(\chi)/p^{i+1} \to I(\chi)/p \to 0`:
it says that every connecting map $`\delta^1 : H^1(G, I(\chi)/p) \to H^2(G, I(\chi)/p^i)` vanishes,
and that multiplication by $`p` is injective on $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+1})`
for every $`i`. Once it holds, every reduction $`H^1(G, I(\chi)/p^n) \to H^1(G, I(\chi)/p^j)`
between two levels is surjective, not only those onto the bottom level, so that a class at one level
lifts through the whole tower of coefficients; this is the form in which compatible systems of
crossed homomorphisms are built.

## Main definitions

* {forward}`TauCeti.HasPrescriptionProperty`: surjectivity of every
  $`H^1(G, I(\chi)/p^i) \to H^1(G, I(\chi)/p)`.

## Main results

* {forward}`TauCeti.HasPrescriptionProperty.surjective_explicitCoeff1_reduce`: every reduction
  $`H^1(G, I(\chi)/p^n) \to H^1(G, I(\chi)/p^j)`, $`j \le n`, is surjective.
* {forward}`TauCeti.HasPrescriptionProperty.exists_forall_reduce_eq`: under the prescription
  property a continuous $`1`-cocycle with values in $`I(\chi)/p^j` is the pointwise reduction of one
  with values in $`I(\chi)/p^n`, for $`j \le n`, exactly and not only up to a coboundary.
* {forward}`TauCeti.hasPrescriptionProperty_iff_forall_explicitDelta1_eq_zero`: the property is the
  vanishing of the connecting maps $`H^1(G, I(\chi)/p) \to H^2(G, I(\chi)/p^i)`.
* {forward}`TauCeti.hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow`: the
  property is the injectivity of multiplication by $`p` on
  $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+1})`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2,
  Proposition 6 and Theorem 4.
-/

public section

namespace TauCeti

universe u

open ContCohomology

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- *The prescription property* of a continuous character $`\chi \colon G \to \mathbb{Z}_p^\times`
(Labute's condition on the orientation of a Demushkin group): every reduction
$`H^1(G, I(\chi)/p^i) \to H^1(G, I(\chi)/p)`, for $`i \ge 1`, is surjective. In cocycle terms, every
continuous crossed homomorphism $`G \to I(\chi)/p` is, modulo principal ones, the reduction of a
continuous crossed homomorphism $`G \to I(\chi)/p^i`. -/
def HasPrescriptionProperty (χ : G →ₜ* ℤ_[p]ˣ) : Prop :=
  ∀ (i : ℕ) (hi : 1 ≤ i),
    Function.Surjective
      (explicitCoeff1 G (ZModTwist χ i) (ZModTwist.reduce χ hi) continuous_of_discreteTopology)

/-- The defining property of {name}`HasPrescriptionProperty`, available to modules that only see the
declaration and not its body. -/
theorem hasPrescriptionProperty_iff (χ : G →ₜ* ℤ_[p]ˣ) :
    HasPrescriptionProperty χ ↔ ∀ (i : ℕ) (hi : 1 ≤ i),
      Function.Surjective
        (explicitCoeff1 G (ZModTwist χ i) (ZModTwist.reduce χ hi)
          continuous_of_discreteTopology) :=
  Iff.rfl

/-! ### Lifting through the whole tower of coefficients

The defining property lifts classes from the bottom level $`I(\chi)/p`; by exactness at
$`H^1(G, I(\chi)/p^{j+1})` of the sequence
$`0 \to I(\chi)/p \to I(\chi)/p^{j+1} \to I(\chi)/p^j \to 0` and induction on $`j`, classes lift
between any two levels. -/

namespace HasPrescriptionProperty

variable {χ : G →ₜ* ℤ_[p]ˣ} (hχ : HasPrescriptionProperty χ)
include hχ

/-- *Every reduction $`H^1(G, I(\chi)/p^n) \to H^1(G, I(\chi)/p^j)` is surjective* under the
prescription property, not only the reductions onto the bottom level $`I(\chi)/p`. -/
theorem surjective_explicitCoeff1_reduce : ∀ {j n : ℕ} (h : j ≤ n),
    Function.Surjective
      (explicitCoeff1 G (ZModTwist χ n) (ZModTwist.reduce χ h) continuous_of_discreteTopology) := by
  intro j
  induction j with
  | zero => exact fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | succ j ih =>
    intro n hn c
    -- lift the reduction of `c` to level `j` up to level `n`, and reduce the lift to level `j + 1`
    obtain ⟨c', hc'⟩ := ih (Nat.le_of_succ_le hn) (explicitCoeff1 G (ZModTwist χ (j + 1))
      (ZModTwist.reduce χ (Nat.le_succ j)) continuous_of_discreteTopology c)
    -- the difference from `c` dies at level `j`, so it is `pʲ` times a class at the bottom level
    have hker : c - explicitCoeff1 G (ZModTwist χ n) (ZModTwist.reduce χ hn)
        continuous_of_discreteTopology c' ∈
        (explicitCoeff1 G (ZModTwist χ (j + 1)) (ZModTwist.reduce χ (Nat.le_succ j))
          continuous_of_discreteTopology).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ZModTwist.explicitCoeff1_reduce_explicitCoeff1_reduce,
        hc', sub_self]
    have hS := (ZModTwist.shortExact χ (Nat.add_comm 1 j)).explicitLongExact_H1B
    rw [ZModTwist.shortExact_inclDistribMulActionHom,
      ZModTwist.shortExact_projDistribMulActionHom] at hS
    rw [← hS] at hker
    obtain ⟨e, he⟩ := hker
    -- lift that bottom class to level `n - j` and multiply it back by `pʲ`
    have h1 : 1 ≤ n - j := by omega
    have hnj : n - j + j = n := Nat.sub_add_cancel (Nat.le_of_succ_le hn)
    obtain ⟨e', he'⟩ := hχ (n - j) h1 e
    refine ⟨c' + explicitCoeff1 G (ZModTwist χ (n - j)) (ZModTwist.mulPow χ hnj)
      continuous_of_discreteTopology e', ?_⟩
    rw [map_add, ZModTwist.explicitCoeff1_reduce_explicitCoeff1_mulPow χ hnj (Nat.add_comm 1 j) h1
      hn, he', he]
    abel

/-- *Cocycles lift exactly under the prescription property.* A continuous $`1`-cocycle
$`f : G \to I(\chi)/p^j` is the pointwise reduction of a continuous $`1`-cocycle
$`G \to I(\chi)/p^n`, $`j \le n`, exactly and not only up to a coboundary, which is all that the
surjectivity on $`H^1` defining the prescription property provides. -/
theorem exists_forall_reduce_eq {j n : ℕ} (h : j ≤ n)
    (f : Z1 G (ZModTwist χ j)) :
    ∃ f' : Z1 G (ZModTwist χ n),
      ∀ x, ZModTwist.reduce χ h ((f' : G → ZModTwist χ n) x) = (f : G → ZModTwist χ j) x := by
  obtain ⟨y, hy⟩ := hχ.surjective_explicitCoeff1_reduce h (f : H1 G (ZModTwist χ j))
  induction y using QuotientAddGroup.induction_on with
  | _ f₁ =>
  rw [explicitCoeff1_mk, H1pi_eq_iff, mem_B1_iff] at hy
  obtain ⟨m, hm⟩ := hy
  obtain ⟨m', rfl⟩ := ZModTwist.reduce_surjective χ h m
  refine ⟨f₁ - ⟨d0 G (ZModTwist χ n) m', B1_le_Z1 G _ (d0_mem_B1 m')⟩, fun x ↦ ?_⟩
  -- `cocyclesMap1_apply` is used as a term: its continuity argument is stated for the coerced
  -- additive homomorphism, which `rw` cannot match against the bundled equivariant one.
  have hx : x • ZModTwist.reduce χ h m' - ZModTwist.reduce χ h m' =
      ZModTwist.reduce χ h ((f₁ : G → ZModTwist χ n) x) - (f : G → ZModTwist χ j) x :=
    (hm x).trans (congrArg (· - (f : G → ZModTwist χ j) x)
      (cocyclesMap1_apply G _ G _ (ContinuousMonoidHom.id G) _ continuous_of_discreteTopology
        (fun g m ↦ (ZModTwist.reduce χ h).map_smul g m) f₁ x))
  have hd : ((⟨d0 G (ZModTwist χ n) m', B1_le_Z1 G _ (d0_mem_B1 m')⟩ :
      Z1 G (ZModTwist χ n)) : G → ZModTwist χ n) = d0 G (ZModTwist χ n) m' :=
    rfl
  rw [AddSubgroup.coe_sub, Pi.sub_apply, hd, d0_apply, map_sub, map_sub, map_smul, hx,
    sub_sub_cancel]

/-- Under the prescription property every connecting map
$`\delta^1 : H^1(G, I(\chi)/p^j) \to H^2(G, I(\chi)/p^i)` of a sequence
$`0 \to I(\chi)/p^i \to I(\chi)/p^{i+j} \to I(\chi)/p^j \to 0` vanishes. -/
theorem explicitDelta1_shortExact_eq_zero [ContinuousMul G] {i j n : ℕ} (h : i + j = n) :
    (ZModTwist.shortExact χ h).explicitDelta1 = 0 := by
  have hS := (ZModTwist.shortExact χ h).explicitLongExact_H1C
  rw [ZModTwist.shortExact_projDistribMulActionHom] at hS
  rw [← AddMonoidHom.ker_eq_top_iff, ← hS, AddMonoidHom.range_eq_top]
  exact hχ.surjective_explicitCoeff1_reduce _

/-- Under the prescription property multiplication by $`p^j` is injective on
$`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+j})`. -/
theorem injective_explicitCoeff2_mulPow [ContinuousMul G] {i j n : ℕ} (h : i + j = n) :
    Function.Injective (explicitCoeff2 G (ZModTwist χ i) (ZModTwist.mulPow χ h)
      continuous_of_discreteTopology) := by
  have hS := (ZModTwist.shortExact χ h).explicitLongExact_H2A
  rw [ZModTwist.shortExact_inclDistribMulActionHom] at hS
  rw [← AddMonoidHom.ker_eq_bot_iff, ← hS, AddMonoidHom.range_eq_bot_iff]
  exact hχ.explicitDelta1_shortExact_eq_zero h

end HasPrescriptionProperty

/-! ### The cohomological reformulations (Labute, Prop. 6) -/

/-- *The prescription property is the vanishing of the connecting maps*
$`\delta^1 : H^1(G, I(\chi)/p) \to H^2(G, I(\chi)/p^i)` of the sequences
$`0 \to I(\chi)/p^i \to I(\chi)/p^{i+1} \to I(\chi)/p \to 0`, for every $`i` (Labute, Prop. 6). -/
theorem hasPrescriptionProperty_iff_forall_explicitDelta1_eq_zero [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) :
    HasPrescriptionProperty χ ↔
      ∀ (i n : ℕ) (h : i + 1 = n), (ZModTwist.shortExact χ h).explicitDelta1 = 0 := by
  refine ⟨fun hχ i n h ↦ hχ.explicitDelta1_shortExact_eq_zero h, fun hδ n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS := (ZModTwist.shortExact χ (rfl : i + 1 = i + 1)).explicitLongExact_H1C
  rw [ZModTwist.shortExact_projDistribMulActionHom, hδ i _ rfl, AddMonoidHom.ker_zero,
    AddMonoidHom.range_eq_top] at hS
  exact hS

/-- *The prescription property is the injectivity of multiplication by {lean}`p` on $`H^2`*,
$`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+1})`, for every $`i` (Labute, Prop. 6). -/
theorem hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) :
    HasPrescriptionProperty χ ↔ ∀ (i n : ℕ) (h : i + 1 = n),
      Function.Injective (explicitCoeff2 G (ZModTwist χ i) (ZModTwist.mulPow χ h)
        continuous_of_discreteTopology) := by
  rw [hasPrescriptionProperty_iff_forall_explicitDelta1_eq_zero]
  refine forall₃_congr fun i n h ↦ ?_
  rw [← AddMonoidHom.range_eq_bot_iff, (ZModTwist.shortExact χ h).explicitLongExact_H2A,
    ZModTwist.shortExact_inclDistribMulActionHom, AddMonoidHom.ker_eq_bot_iff]

end TauCeti
