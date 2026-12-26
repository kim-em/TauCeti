/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2ZMod
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The second cohomology of the twisted coefficients $`I(\chi)/p^i`

Let $`G` be a topological group and $`\chi : G \to \mathbb{Z}_p^\times` a continuous character with
the prescription property ({name}`TauCeti.HasPrescriptionProperty`), so that multiplication by $`p`
is injective on $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+1})` for every $`i`. Suppose moreover
that $`H^2(G, -)` is right exact on the tower of twisted coefficients, in the sense that every
reduction $`H^2(G, I(\chi)/p^{i+1}) \to H^2(G, I(\chi)/p)` is surjective, and that
$`H^2(G, I(\chi)/p)` has order $`p`. Then the short exact sequences
$`0 \to I(\chi)/p^i \to I(\chi)/p^{i+1} \to I(\chi)/p \to 0` give short exact sequences

```
0 → H²(G, I(χ)/pⁱ) → H²(G, I(χ)/pⁱ⁺¹) → H²(G, I(χ)/p) → 0,
```

so $`H^2(G, I(\chi)/p^i)` has order $`p^i`; and a class of $`H^2(G, I(\chi)/p^{i+1})` whose
reduction to $`H^2(G, I(\chi)/p)` is nonzero has order $`p^{i+1}`, because $`p` times it is the
multiplication by $`p` of its reduction to level $`i`. Hence $`H^2(G, I(\chi)/p^i)` is cyclic of
order $`p^i`, and isomorphic to $`\mathbb{Z}/p^i`.

The right exactness hypothesis holds when $`G` is compact with $`cd_p G \le 2`, because the
connecting map $`H^2(G, I(\chi)/p) \to H^3(G, I(\chi)/p^i)` then vanishes
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension")}`TauCeti.ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two`,
in the module
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension`). The
hypotheses are met by the canonical character of an infinite Demushkin group, where the result is
the finite-level form of the statement that the dualizing module of such a group is
$`\mathbb{Q}_p/\mathbb{Z}_p` with $`G` acting through its orientation (Serre's exposé, §9); that
specialization lives in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.TwistedCoefficients`.

## Main results

* {forward}`TauCeti.HasPrescriptionProperty.natCard_H2_zModTwist`: $`H^2(G, I(\chi)/p^i)` has order
  $`p^i`.
* {forward}`TauCeti.HasPrescriptionProperty.addOrderOf_eq_pow_of_explicitCoeff2_reduce_ne_zero`: a
  class of $`H^2(G, I(\chi)/p^{i+1})` with nonzero reduction to $`H^2(G, I(\chi)/p)` has order
  $`p^{i+1}`.
* {forward}`TauCeti.HasPrescriptionProperty.isAddCyclic_H2_zModTwist`,
  {forward}`TauCeti.HasPrescriptionProperty.nonempty_addEquiv_H2_zModTwist_zmod`:
  $`H^2(G, I(\chi)/p^i)` is cyclic, isomorphic to $`\mathbb{Z}/p^i`.
* {forward}`TauCeti.HasPrescriptionProperty.moduleBaer_H2_zModTwist`: $`H^2(G, I(\chi)/p^i)`
  satisfies Baer's criterion over $`\mathbb{Z}/p^i`, so that
  $`\operatorname{Hom}(-, H^2(G, I(\chi)/p^i))` is exact on the groups killed by $`p^i`.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2,
  Proposition 6.
-/

public section

namespace TauCeti

universe u

open ContCohomology

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ}

/-! ### The order and cyclicity of $`H^2(G, I(\chi)/p^i)` -/

namespace HasPrescriptionProperty

variable [ContinuousMul G] (hχ : HasPrescriptionProperty χ)
include hχ

/-- Under the prescription property, a class of $`H^2(G, I(\chi)/p^{i+1})` whose reduction to
$`H^2(G, I(\chi)/p)` is nonzero is not killed by $`p^i`: {lean}`p` times the class is the
multiplication by {lean}`p` of its reduction to level {lean}`i`, which is injective, and the
reduction has the same image at the bottom level. -/
theorem pow_nsmul_ne_zero_of_explicitCoeff2_reduce_ne_zero (i : ℕ) :
    ∀ c : H2 G (ZModTwist χ (i + 1)),
      explicitCoeff2 G (ZModTwist χ (i + 1)) (ZModTwist.reduce χ (Nat.le_add_left 1 i))
        continuous_of_discreteTopology c ≠ 0 → p ^ i • c ≠ 0 := by
  induction i with
  | zero =>
    intro c hc h0
    rw [pow_zero, one_nsmul] at h0
    exact hc (by rw [h0, map_zero])
  | succ i ih =>
    intro c hc
    have hred := ih (explicitCoeff2 G (ZModTwist χ (i + 1 + 1))
      (ZModTwist.reduce χ (Nat.le_succ (i + 1))) continuous_of_discreteTopology c)
      (by rwa [ZModTwist.explicitCoeff2_reduce_explicitCoeff2_reduce])
    have hpc : p • c = explicitCoeff2 G (ZModTwist χ (i + 1))
        (ZModTwist.mulPow χ (rfl : i + 1 + 1 = i + 1 + 1)) continuous_of_discreteTopology
        (explicitCoeff2 G (ZModTwist χ (i + 1 + 1)) (ZModTwist.reduce χ (Nat.le_succ (i + 1)))
          continuous_of_discreteTopology c) := by
      rw [ZModTwist.explicitCoeff2_mulPow_explicitCoeff2_reduce, pow_one]
    rw [pow_succ', mul_nsmul, hpc, ← map_nsmul]
    exact fun h ↦ hred (hχ.injective_explicitCoeff2_mulPow rfl (h.trans (map_zero _).symm))

/-- Under the prescription property, a class of $`H^2(G, I(\chi)/p^{i+1})` whose reduction to
$`H^2(G, I(\chi)/p)` is nonzero has order exactly $`p^{i+1}`. -/
theorem addOrderOf_eq_pow_of_explicitCoeff2_reduce_ne_zero (i : ℕ) (c : H2 G (ZModTwist χ (i + 1)))
    (hc : explicitCoeff2 G (ZModTwist χ (i + 1)) (ZModTwist.reduce χ (Nat.le_add_left 1 i))
      continuous_of_discreteTopology c ≠ 0) :
    addOrderOf c = p ^ (i + 1) :=
  addOrderOf_eq_prime_pow (hχ.pow_nsmul_ne_zero_of_explicitCoeff2_reduce_ne_zero i c hc)
    (nsmul_H2_eq_zero (ZModTwist.pow_nsmul_eq_zero χ (i + 1)) c)

variable (hsurj : ∀ i : ℕ, Function.Surjective (explicitCoeff2 G (ZModTwist χ (i + 1))
    (ZModTwist.reduce χ (Nat.le_add_left 1 i)) continuous_of_discreteTopology))
  (hcard : Nat.card (H2 G (ZModTwist χ 1)) = p)
include hsurj hcard

/-- *The order of $`H^2(G, I(\chi)/p^i)`.* Under the prescription property, if every reduction
$`H^2(G, I(\chi)/p^{i+1}) \to H^2(G, I(\chi)/p)` is surjective and $`H^2(G, I(\chi)/p)` has order
{lean}`p`, then $`H^2(G, I(\chi)/p^i)` has order $`p^i`. -/
theorem natCard_H2_zModTwist (i : ℕ) : Nat.card (H2 G (ZModTwist χ i)) = p ^ i := by
  induction i with
  | zero => rw [pow_zero, Nat.card_unique]
  | succ i ih =>
    -- the short exact sequence `0 → H²(I(χ)/pⁱ) → H²(I(χ)/pⁱ⁺¹) → H²(I(χ)/p) → 0`
    have hS := (ZModTwist.shortExact χ (rfl : i + 1 = i + 1)).explicitLongExact_H2B
    rw [ZModTwist.shortExact_inclDistribMulActionHom,
      ZModTwist.shortExact_projDistribMulActionHom] at hS
    rw [← AddSubgroup.card_ker_mul_card_of_surjective (hsurj i), ← hS,
      ← Nat.card_congr (AddMonoidHom.ofInjective (hχ.injective_explicitCoeff2_mulPow rfl)).toEquiv,
      ih, hcard, pow_succ]

/-- *$`H^2(G, I(\chi)/p^i)` is cyclic.* Under the prescription property, if every reduction
$`H^2(G, I(\chi)/p^{i+1}) \to H^2(G, I(\chi)/p)` is surjective and $`H^2(G, I(\chi)/p)` has order
{lean}`p`, then $`H^2(G, I(\chi)/p^i)` is cyclic: any lift of a nonzero class of
$`H^2(G, I(\chi)/p)` generates it. -/
theorem isAddCyclic_H2_zModTwist (i : ℕ) : IsAddCyclic (H2 G (ZModTwist χ i)) := by
  cases i with
  | zero => infer_instance
  | succ i =>
    have : Finite (H2 G (ZModTwist χ (i + 1))) :=
      Nat.finite_of_card_ne_zero ((hχ.natCard_H2_zModTwist hsurj hcard _).trans_ne
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    have : Finite (H2 G (ZModTwist χ 1)) :=
      Nat.finite_of_card_ne_zero (hcard.trans_ne (Fact.out : p.Prime).ne_zero)
    have : Nontrivial (H2 G (ZModTwist χ 1)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; exact (Fact.out : p.Prime).one_lt)
    obtain ⟨y, hy⟩ := exists_ne (0 : H2 G (ZModTwist χ 1))
    obtain ⟨c, rfl⟩ := hsurj i y
    exact isAddCyclic_of_addOrderOf_eq_card c
      ((hχ.addOrderOf_eq_pow_of_explicitCoeff2_reduce_ne_zero i c hy).trans
        (hχ.natCard_H2_zModTwist hsurj hcard _).symm)

/-- *$`H^2(G, I(\chi)/p^i) \cong \mathbb{Z}/p^i`.* Under the prescription property, if every
reduction $`H^2(G, I(\chi)/p^{i+1}) \to H^2(G, I(\chi)/p)` is surjective and $`H^2(G, I(\chi)/p)`
has order {lean}`p`, then $`H^2(G, I(\chi)/p^i)` is isomorphic to $`\mathbb{Z}/p^i` as an additive
group. -/
theorem nonempty_addEquiv_H2_zModTwist_zmod (i : ℕ) :
    Nonempty (H2 G (ZModTwist χ i) ≃+ ZMod (p ^ i)) :=
  have := hχ.isAddCyclic_H2_zModTwist hsurj hcard i
  ⟨addEquivOfAddCyclicCardEq
    ((hχ.natCard_H2_zModTwist hsurj hcard i).trans (Nat.card_zmod _).symm)⟩

/-- *$`H^2(G, I(\chi)/p^i)` is self-injective over $`\mathbb{Z}/p^i`.* Under the prescription
property, if every reduction $`H^2(G, I(\chi)/p^{i+1}) \to H^2(G, I(\chi)/p)` is surjective and
$`H^2(G, I(\chi)/p)` has order {lean}`p`, then $`H^2(G, I(\chi)/p^i)`, a $`\mathbb{Z}/p^i`-module
isomorphic to $`\mathbb{Z}/p^i`, satisfies Baer's criterion over $`\mathbb{Z}/p^i`:
$`\operatorname{Hom}(-, H^2(G, I(\chi)/p^i))` is exact on the groups killed by $`p^i`. -/
theorem moduleBaer_H2_zModTwist (i : ℕ) : Module.Baer (ZMod (p ^ i)) (H2 G (ZModTwist χ i)) :=
  have : NeZero (p ^ i) := ⟨pow_ne_zero i (Fact.out : p.Prime).ne_zero⟩
  (hχ.nonempty_addEquiv_H2_zModTwist_zmod hsurj hcard i).elim fun e ↦
    Module.Baer.of_addEquiv_zmod e

end HasPrescriptionProperty

end TauCeti
