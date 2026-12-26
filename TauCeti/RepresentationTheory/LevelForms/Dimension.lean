/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.DoubleCoset.Mass
public import TauCeti.RepresentationTheory.LevelForms.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.LevelForms.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensions of spaces of level forms

Let $`G` be a group with subgroups $`\Gamma` and $`J`, and $`M` a finite-dimensional vector space
over a field $`K` with a right action $`m \mid u = \rho(\operatorname{op}(u))(m)` of $`J`. The space
of level forms $`S_{\Gamma}(J, M) = \operatorname{levelForms}(\rho, \Gamma)` is identified, by
evaluation at representatives $`c(q)` of the classes $`q \in \Gamma \backslash G / J`, with the
product of the invariants of the stabilisers $`S_q = J \cap (c q)^{-1} \Gamma (c q)`
({name}`Representation.levelFormsEquivPi`). For finitely many classes this gives the dimension
formulas of algebraic modular forms on a group compact at infinity:

* $`\dim S_{\Gamma}(J, M) = \sum_q \dim M^{S_q}`;
* when the stabilisers are finite of order invertible in $`K`, the averaging projector gives
  $`\dim S_{\Gamma}(J, M) = \sum_q |S_q|^{-1} \sum_{u \in S_q} \operatorname{tr}(u \mid M)`;
* the terms $`u = 1` add up to $`\operatorname{mass}(J) \cdot \dim M`, where
  $`\operatorname{mass}(J) = \sum_q |S_q|^{-1}` is the mass of the class set
  ($`\operatorname{orbitMass}(J, G / \Gamma)`, see {name}`TauCeti.orbitMass_eq_finsum_doubleCoset`);
  more generally, if a central subgroup $`Z \le \Gamma \cap J` acts on $`M` through a character
  $`\omega`, the terms $`u \in Z` add up to $`|Z| \cdot \operatorname{mass}(J) \cdot \dim M` when
  $`\omega = 1` and to $`0` otherwise;
* when every stabiliser is trivial,
  $`\dim S_{\Gamma}(J, M) = \#(\Gamma \backslash G / J) \cdot \dim M = \operatorname{mass}(J) \cdot \dim M`,
  and for $`J' \le J` of finite index all of whose stabilisers are trivial,
  $`\dim S_{\Gamma}(J', M) = [J : J'] \cdot \operatorname{mass}(J) \cdot \dim M` by the index
  formula {name}`TauCeti.orbitMass_eq_relIndex_mul_of_le`.

In Gross's convention the stabilisers are $`\Gamma_i = \Gamma \cap t_i J t_i^{-1}`, acting on $`M`
through $`\gamma \mapsto \rho(t_i^{-1} \gamma t_i)`; conjugation by $`t_i = c q` identifies
$`\Gamma_i` with $`S_q` ({name}`TauCeti.natCard_mackeySubgroup_inv_subgroupOf`). Here the
stabilisers are taken inside $`J`, where $`M` is a representation, as in
{name}`Representation.levelFormsEquivPi`.

## Main results

* {forward}`Representation.finrank_levelForms`: $`\dim S_{\Gamma}(J, M) = \sum_q \dim M^{S_q}`.
* {forward}`Representation.natCast_finrank_levelForms`: the character form
  $`\dim S_{\Gamma}(J, M) = \sum_q |S_q|^{-1} \sum_{u \in S_q} \operatorname{tr}(u \mid M)`.
* {forward}`Representation.natCast_finrank_levelForms_eq_central`: the central-term form.
* {forward}`Representation.natCast_finrank_levelForms_eq_orbitMass_mul_add`: the mass form
  $`\dim S_{\Gamma}(J, M) = \operatorname{mass}(J) \cdot \dim M + \sum_q |S_q|^{-1} \sum_{u \in S_q,\, u \ne 1} \operatorname{tr}(u \mid M)`.
* {forward}`Representation.finrank_levelForms_of_mackeySubgroup_eq_bot`,
  {forward}`Representation.finrank_levelForms_eq_orbitMass_mul_of_mackeySubgroup_eq_bot`: the free
  case.
* {forward}`Representation.finrank_levelForms_eq_relIndex_mul_orbitMass_mul`: the dimension at a
  level $`J' \le J` of finite index with trivial stabilisers.

## References

* B. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), §§4–8.

The free case is adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), file
[src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean),
declaration computing the dimension of the level space of smooth forms, and file
[src/Lib/Adelic/Hecke/ClassSums.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Hecke/ClassSums.lean),
declaration equating the number of classes with a class sum.
-/

public section

open MulOpposite Module TauCeti

namespace Representation

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

variable {G : Type*} [Group G] {J : Subgroup G} (ρ : Representation K Jᵐᵒᵖ M) (Γ : Subgroup G)
variable (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

include hc in
/-- *The dimension of the level forms* is the sum over the classes $`q \in \Gamma \backslash G / J`
of the dimensions of the invariants of the stabilisers $`J \cap (c q)^{-1} \Gamma (c q)`, for any
representatives $`c(q)`. -/
theorem finrank_levelForms [Finite (DoubleCoset.Quotient (Γ : Set G) J)] [FiniteDimensional K M] :
    finrank K (ρ.levelForms Γ) = ∑ᶠ q, finrank K
      (invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))) := by
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) J)
  rw [(levelFormsEquivPi ρ Γ c hc).finrank_eq, finrank_pi_fintype, finsum_eq_sum_of_fintype]

include hc in
/-- *The dimension of the level forms as a sum of character averages.* With finitely many classes
and stabilisers $`S_q = J \cap (c q)^{-1} \Gamma (c q)` whose orders are finite and nonzero in
{lean}`K` (for instance finite stabilisers in characteristic zero),
$`\dim S_{\Gamma}(J, M) = \sum_q |S_q|^{-1} \sum_{u \in S_q} \operatorname{tr}(u \mid M)`. -/
theorem natCast_finrank_levelForms [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    [FiniteDimensional K M]
    (hS : ∀ q, (Nat.card ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) : K) ≠ 0) :
    (finrank K (ρ.levelForms Γ) : K) = ∑ᶠ q,
      (Nat.card ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) : K)⁻¹ *
        ∑ᶠ u : (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J, ρ.character (op (u : J)) := by
  rw [finrank_levelForms ρ Γ c hc, Nat.cast_finsum]
  exact finsum_congr fun q ↦ natCast_finrank_invariants_comp_op_subtype ρ _ (hS q)

include hc in
/-- The class-set mass, read in a field of characteristic zero, is $`\sum_q |S_q|^{-1}`. -/
private theorem ratCast_orbitMass [CharZero K] [Finite (DoubleCoset.Quotient (Γ : Set G) J)] :
    ((orbitMass J (G ⧸ Γ) : ℚ) : K) =
      ∑ᶠ q, (Nat.card ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) : K)⁻¹ := by
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) J)
  rw [orbitMass_eq_finsum_doubleCoset_stabilizer c hc, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- *Splitting off a central subgroup from a trace sum.* If $`Z \le \Gamma \cap J` is central in
{lean}`G` and acts on {lean}`M` through a character {lean}`ω`, it lies in every stabiliser
$`S_q = J \cap (c q)^{-1} \Gamma (c q)`, and its elements contribute
$`[\omega = 1] \cdot |Z| \cdot \dim M` to the trace sum over $`S_q`. -/
private theorem finsum_character_eq_central (q : DoubleCoset.Quotient (Γ : Set G) J)
    [Finite ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J)]
    {Z : Subgroup G} (hZJ : Z ≤ J) (hZΓ : Z ≤ Γ) (hZ : Z ≤ Subgroup.center G) (ω : Z →* K)
    [Decidable (ω = 1)] (hω : ∀ (z : Z) (m : M), ρ (op ⟨z, hZJ z.property⟩) m = ω z • m) :
    ∑ᶠ u : (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J, ρ.character (op (u : J)) =
      (if ω = 1 then (Nat.card Z : K) else 0) * finrank K M +
        ∑ᶠ (u : (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) (_ : ((u : J) : G) ∉ Z),
          ρ.character (op (u : J)) := by
  set S := (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J
  -- a central element of `Γ ∩ J` fixes every coset `(c q)⁻¹ Γ`
  have hZS (z : G) (hz : z ∈ Z) : (⟨z, hZJ hz⟩ : J) ∈ S := by
    rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, inv_inv]
    refine ⟨hZJ hz, ?_⟩
    rw [Subgroup.coe_mk, Subgroup.mem_center_iff.mp (hZ hz) (c q), mul_inv_cancel_right]
    exact hZΓ hz
  let e : {u : S // ((u : J) : G) ∈ Z} ≃ Z :=
    { toFun u := ⟨u.val.val.val, u.property⟩
      invFun z := ⟨⟨⟨z.val, hZJ z.property⟩, hZS z.val z.property⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have := Finite.of_equiv _ e
  have := Fintype.ofFinite Z
  rw [← finsum_mem_univ, ← Set.union_compl_self {u : S | ((u : J) : G) ∈ Z},
    finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _)]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the elements of `Z` act by scalars, and `∑_{z ∈ Z} ω z` is `|Z|` or `0`
    simp only [Set.mem_ofPred_eq]
    rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv e.symm]
    simp only [Equiv.coe_fn_symm_mk, e, character_eq_finrank_mul_of_apply_eq_smul ρ (hω _)]
    rw [← mul_finsum, finsum_eq_sum_of_fintype, sum_hom_units, mul_comm]
    split_ifs <;> simp [Nat.card_eq_fintype_card]
  · -- membership in the complement is the `∉` condition
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

include hc in
/-- *The dimension of the level forms, central-term form.* Let $`Z \le \Gamma \cap J` be central in
{lean}`G` and act on {lean}`M` through a character {lean}`ω`, as the centre $`Z_G(F) \cap J` does on
an irreducible coefficient module. Over a field of characteristic zero, with finitely many classes
and finite stabilisers $`S_q = J \cap (c q)^{-1} \Gamma (c q)`,
$`\dim S_{\Gamma}(J, M) = [\omega = 1] \cdot |Z| \cdot \operatorname{mass}(J) \cdot \dim M + \sum_q |S_q|^{-1} \sum_{u \in S_q \setminus Z} \operatorname{tr}(u \mid M)`.
-/
theorem natCast_finrank_levelForms_eq_central [CharZero K]
    [Finite (DoubleCoset.Quotient (Γ : Set G) J)] [FiniteDimensional K M]
    (hfin : ∀ q, Finite ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J))
    {Z : Subgroup G} (hZJ : Z ≤ J) (hZΓ : Z ≤ Γ) (hZ : Z ≤ Subgroup.center G) (ω : Z →* K)
    [Decidable (ω = 1)] (hω : ∀ (z : Z) (m : M), ρ (op ⟨z, hZJ z.property⟩) m = ω z • m) :
    (finrank K (ρ.levelForms Γ) : K) =
      (if ω = 1 then (Nat.card Z : K) else 0) * (orbitMass J (G ⧸ Γ) : K) * finrank K M +
        ∑ᶠ q, (Nat.card ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) : K)⁻¹ *
          ∑ᶠ (u : (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) (_ : ((u : J) : G) ∉ Z),
            ρ.character (op (u : J)) := by
  rw [natCast_finrank_levelForms ρ Γ c hc fun q ↦
      have := hfin q
      Nat.cast_ne_zero.mpr Nat.card_pos.ne',
    ratCast_orbitMass Γ c hc,
    mul_comm (if ω = 1 then _ else _), mul_assoc, finsum_mul, ← finsum_add_distrib
      (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun q ↦ ?_
  have := hfin q
  rw [finsum_character_eq_central ρ Γ c q hZJ hZΓ hZ ω hω, mul_add]

include hc in
/-- *The dimension of the level forms, mass form.* Over a field of characteristic zero, with
finitely many classes and finite stabilisers $`S_q = J \cap (c q)^{-1} \Gamma (c q)`,
$`\dim S_{\Gamma}(J, M) = \operatorname{mass}(J) \cdot \dim M + \sum_q |S_q|^{-1} \sum_{u \in S_q,\, u \ne 1} \operatorname{tr}(u \mid M)`:
the identity elements contribute the mass times the dimension. -/
theorem natCast_finrank_levelForms_eq_orbitMass_mul_add [CharZero K]
    [Finite (DoubleCoset.Quotient (Γ : Set G) J)] [FiniteDimensional K M]
    (hfin : ∀ q, Finite ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J)) :
    (finrank K (ρ.levelForms Γ) : K) =
      (orbitMass J (G ⧸ Γ) : K) * finrank K M +
        ∑ᶠ q, (Nat.card ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) : K)⁻¹ *
          ∑ᶠ (u : (mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J) (_ : u ≠ 1),
            ρ.character (op (u : J)) := by
  classical
  -- the central-term form for the trivial subgroup and the trivial character
  have hω (z : (⊥ : Subgroup G)) (m : M) :
      ρ (op ⟨z, bot_le (a := J) z.property⟩) m = (1 : (⊥ : Subgroup G) →* K) z • m := by
    obtain ⟨z, hz⟩ := z
    obtain rfl := Subgroup.mem_bot.mp hz
    simp only [MonoidHom.one_apply, one_smul]
    exact LinearMap.congr_fun ρ.map_one m
  rw [natCast_finrank_levelForms_eq_central ρ Γ c hc hfin bot_le bot_le bot_le 1 hω,
    Subgroup.card_bot]
  simp only [↓reduceIte, Nat.cast_one, one_mul, Subgroup.mem_bot, OneMemClass.coe_eq_one, ne_eq]

/-- At a free level of positive rank, the double coset set is finite and the coefficient
space is finite-dimensional. Indeed, evaluation identifies the forms with one copy of the
coefficient space per double coset. -/
theorem finite_of_finrank_levelForms_pos_of_mackeySubgroup_eq_bot
    (h : ∀ g : G, mackeySubgroup g J Γ = ⊥) (hr : 0 < finrank K (ρ.levelForms Γ)) :
    Finite (DoubleCoset.Quotient (Γ : Set G) J) ∧ FiniteDimensional K M := by
  classical
  let Q := DoubleCoset.Quotient (Γ : Set G) J
  let e : ρ.levelForms Γ ≃ₗ[K] (Q → M) :=
    ρ.levelFormsEquivFunOfFree Γ (fun q ↦ q.out) DoubleCoset.out_eq' fun q ↦ h q.out
  have := Module.finite_of_finrank_pos hr
  have : Module.Finite K (Q → M) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : Nontrivial M := by
    by_contra! hM
    have : Subsingleton (ρ.levelForms Γ) := e.injective.subsingleton
    simp only [Module.finrank_zero_of_subsingleton, lt_self_iff_false] at hr
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨(Pi.linearIndependent_single_of_ne_zero (R := K) (ι := Q) fun _ ↦ hm).finite, ?_⟩
  exact Module.Finite.of_injective (LinearMap.const (R := K) (ι := Q)) fun _ _ he ↦
    congrFun he (DoubleCoset.mk Γ J 1)

/-- *The dimension of the level forms with trivial stabilisers.* If $`\Gamma \cap g J g^{-1}` is
trivial for every $`g` and there are finitely many classes,
$`\dim S_{\Gamma}(J, M) = \#(\Gamma \backslash G / J) \cdot \dim M`. No assumption on the field is
needed. -/
theorem finrank_levelForms_of_mackeySubgroup_eq_bot [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    [FiniteDimensional K M] (h : ∀ g : G, mackeySubgroup g J Γ = ⊥) :
    finrank K (ρ.levelForms Γ) = Nat.card (DoubleCoset.Quotient (Γ : Set G) J) * finrank K M := by
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) J)
  rw [(ρ.levelFormsEquivFunOfFree Γ (fun q ↦ q.out) DoubleCoset.out_eq' fun q ↦ h q.out).finrank_eq,
    Module.finrank_pi_fintype]
  simp [Nat.card_eq_fintype_card]

/-- *The dimension of the level forms with trivial stabilisers is the mass times the dimension of
the coefficients*: $`\dim S_{\Gamma}(J, M) = \operatorname{mass}(J) \cdot \dim M`. -/
theorem finrank_levelForms_eq_orbitMass_mul_of_mackeySubgroup_eq_bot
    [Finite (DoubleCoset.Quotient (Γ : Set G) J)] [FiniteDimensional K M]
    (h : ∀ g : G, mackeySubgroup g J Γ = ⊥) :
    (finrank K (ρ.levelForms Γ) : ℚ) = orbitMass J (G ⧸ Γ) * finrank K M := by
  rw [finrank_levelForms_of_mackeySubgroup_eq_bot ρ Γ h,
    orbitMass_eq_natCard_of_mackeySubgroup_eq_bot h, Nat.cast_mul]

/-- *The dimension at a smaller level with trivial stabilisers.* For $`J' \le J` of finite index,
finitely many classes in $`\Gamma \backslash G / J`, and $`\Gamma \cap g J' g^{-1}` trivial for
every $`g`, the level forms of level {lean}`J'` with coefficients {lean}`M` restricted to {lean}`J'`
have dimension $`[J : J'] \cdot \operatorname{mass}(J) \cdot \dim M`. The stabilisers
$`\Gamma \cap g J g^{-1}` need not be trivial; they are finite because {lean}`J'` has finite index
in {lean}`J`. -/
theorem finrank_levelForms_eq_relIndex_mul_orbitMass_mul {J' : Subgroup G} (hle : J' ≤ J)
    [J'.IsFiniteRelIndex J] [Finite (DoubleCoset.Quotient (Γ : Set G) J)] [FiniteDimensional K M]
    (h : ∀ g : G, mackeySubgroup g J' Γ = ⊥) :
    (finrank K (levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion hle))) Γ) : ℚ) =
      J'.relIndex J * orbitMass J (G ⧸ Γ) * finrank K M := by
  have := Finite.of_equiv _ (doubleCosetQuotientEquivOrbitRelQuotient Γ J)
  have := finite_orbitRelQuotient_of_le (X := G ⧸ Γ) hle
  have := Finite.of_equiv _ (doubleCosetQuotientEquivOrbitRelQuotient Γ J').symm
  have h' := orbitMass_eq_natCard_of_mackeySubgroup_eq_bot h
  rw [finrank_levelForms_of_mackeySubgroup_eq_bot _ Γ h, Nat.cast_mul, ← h',
    orbitMass_eq_relIndex_mul_of_le hle]

end Representation
