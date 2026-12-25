/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Summand
public import TauCeti.LowDimTopology.Bordered.TypeA.OneStrand
import TauCeti.Algebra.BigOperators.Group.List
import scripts.DocRoles

set_option doc.verso true

/-!
# The grading of the type $`A` module of three points

Let $`M` be a matching and $`k < i < j` three points such that $`i` is the only point strictly
between $`k` and $`j`, and $`k` and $`j` are matched. The one-generator type $`A` module of three
points ({name}`TauCeti.StrandsAlgebra.threePointTypeA`) over the summand of the algebra of $`M` with
one strand has the operations $`m_2(x, I(i)) = x` and
$`m_{n+3}(x, \rho_{ij}, \rho_{kj}, \ldots, \rho_{kj}, \rho_{ki}) = x`. This file grades it, over the
grading of the summand by the grading group $`G` = {name}`TauCeti.StrandGradingGroup` $`\alpha`
({name}`TauCeti.StrandsAlgebra.matchedSummandGradedPart`), by a $`G`-set $`S` with the generator in
a degree $`s_0`. The group $`G` is the ambient extension containing the group $`G'` of Lipshitz,
Ozsváth and Thurston as its subgroup {name}`TauCeti.StrandGradingGroup.gPrime`; all chord gradings
lie in it.

A graded $`A_\infty` module has $`m_{n+1}` of degree $`\lambda^{n-1}`. Write $`a`, $`b` and $`c` for
the gradings of $`\rho_{ij}`, $`\rho_{ki}` and $`\rho_{kj}`; since
$`\rho_{ki} \rho_{ij} = \rho_{kj}`, the grading is multiplicative and $`c = b a`. The input
$`(\rho_{ij}, \rho_{kj}, \ldots, \rho_{kj}, \rho_{ki})`, with $`n` copies of $`\rho_{kj}`, has
degree $`a (b a)^n b = (a b)^{n+1}`, so the operation $`m_{n+3}` on it has degree
$`(\lambda a b)^{-(n+1)}` on the generator. Hence the module is graded with its generator in degree
$`s_0` as soon as $`\lambda a b` fixes $`s_0`
({forward}`TauCeti.StrandsAlgebra.isGraded_threePointTypeA`): every other nonzero operation reads an
idempotent coordinate, which vanishes off the grading $`1`, or chord coordinates, which vanish off
the gradings of the chords. The canonical choice is the set of left cosets of the subgroup generated
by $`\lambda a b`, with $`s_0` the coset of $`1`.

These gradings, together with gradings of type $`D` structures, grade the box tensor products
({name}`TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart`); for the torus algebra this
grades the pairings of the solid-torus modules, in
{module -checked}`TauCeti.LowDimTopology.Bordered.Torus.Grading`.

## Main results

* {forward}`TauCeti.StrandsAlgebra.isGraded_threePointTypeA`: the module of three points is graded,
  with its generator in any degree fixed by $`\lambda a b`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of $`A_\infty` modules by $`G`-sets) and §11.2 (the gradings of the type $`A` modules of
  solid tori, by the cosets of a cyclic subgroup).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram StrandGradingGroup

variable {R α β : Type*} [CommRing R] [CharP R 2] [LinearOrder α] [Fintype α] [DecidableEq β]
  {M : α → β} {k i j : α} {hki : k < i} {hij : i < j} {hM : M k = M j}
  {hbetween : ∀ m, k < m → m < j → m = i} {S : Type*} [MulAction (StrandGradingGroup α) S]

/-- Since $`\lambda` is central, $`\lambda^{n+1} (a (b a)^n b) = (\lambda a b)^{n+1}`: the degree of
the input $`(\rho_{ij}, \rho_{kj}, \ldots, \rho_{kj}, \rho_{ki})` of $`m_{n+3}`, shifted by
$`\lambda^{n+1}`. -/
private theorem lambda_pow_succ_mul_mul_pow_mul (a b : StrandGradingGroup α) (n : ℕ) :
    lambda ^ (n + 1) * (a * (b * a) ^ n * b) = (lambda * a * b) ^ (n + 1) := by
  rw [← mul_pow_mul, mul_assoc, ← pow_succ, mul_assoc, (commute_lambda (a * b)).mul_pow]

/-- The higher operations of the module of three points vanish unless their inputs have the gradings
{lean}`a`, $`c`, …, $`c`, $`b` of $`\rho_{ij}`, $`\rho_{kj}`, …, $`\rho_{kj}`, $`\rho_{ki}`. -/
private theorem threePointTypeA_act_add_two_eq_zero {n : ℕ}
    {g : Fin (n + 2) → StrandGradingGroup α} {a : Fin (n + 2) → matchedSummand R M 1}
    (ha : ∀ l, a l ∈ matchedSummandGradedPart R M 1 (g l))
    (hg : ¬(g 0 = (single i j hij.le).grading ∧
      (∀ l : Fin n, g l.succ.castSucc = (single k j (hki.trans hij).le).grading) ∧
      g (Fin.last (n + 1)) = (single k i hki.le).grading)) (x : R) :
    (threePointTypeA R M hki hij hM hbetween).act (n + 2) a x = 0 := by
  rw [threePointTypeA_act_add_two_apply]
  by_cases h0 : g 0 = (single i j hij.le).grading
  · by_cases hl : g (Fin.last (n + 1)) = (single k i hki.le).grading
    · obtain ⟨l, hl'⟩ :
          ∃ l : Fin n, g l.succ.castSucc ≠ (single k j (hki.trans hij).le).grading := by
        by_contra! h
        exact hg ⟨h0, h, hl⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ l)
        (oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart (ha _) _ (Ne.symm hl'))]
      simp
    · rw [oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart (ha _) hki (Ne.symm hl)]
      simp
  · rw [oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart (ha 0) hij (Ne.symm h0)]
    simp

/-- *The module of three points is graded* by any {lean}`StrandGradingGroup α`-set {lean}`S`, with
its generator in a degree {lean}`s₀` fixed by $`\lambda a b`, where {lean}`a` and $`b` are the
gradings of $`\rho_{ij}` and $`\rho_{ki}`. Its operation $`m_{n+1}` has degree $`\lambda^{n-1}`,
that is, $`l^{1-n}` for $`l = \lambda^{-1}`. -/
theorem isGraded_threePointTypeA {s₀ : S}
    (hs₀ : (lambda * (single i j hij.le).grading * (single k i hki.le).grading) • s₀ = s₀) :
    (threePointTypeA R M hki hij hM hbetween).IsGraded (matchedSummandGradedPart R M 1)
      (concentratedGradedPart R s₀) lambda⁻¹ := by
  rw [UngradedAInfinityRightModule.isGraded_iff]
  intro n g a s m ha hm
  rw [mem_concentratedGradedPart_iff] at hm ⊢
  rcases hm with rfl | rfl
  swap
  · exact Or.inr (map_zero _)
  refine or_iff_not_imp_left.2 fun ht ↦ ?_
  rcases n with _ | _ | n
  · simp
  · -- `m₂` reads the coordinate of an idempotent, which vanishes off the grading `1`.
    have hg : g 0 ≠ 1 := fun h ↦ ht (by simp [h])
    rw [threePointTypeA_act_one_apply,
      oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart (ha 0) hg, zero_mul]
  · refine threePointTypeA_act_add_two_eq_zero ha (fun ⟨h0, hmid, hl⟩ ↦ ht ?_) m
    -- The input has degree `a (b a)^n b = (a b)^{n+1}`, and `λ a b` fixes `s₀`.
    rw [List.prod_ofFn_eq_mul_pow_mul hmid, h0, hl, grading_single_eq_mul hki.le hij.le,
      smul_smul]
    have he : ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_natCast, inv_pow, ← mul_inv_rev, lambda_pow_succ_mul_mul_pow_mul]
    exact (MulAction.stabilizer _ s).inv_mem ((MulAction.stabilizer _ s).pow_mem hs₀ _)

end StrandsAlgebra

end TauCeti
