/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of polynomial relations from positive powers $`S \cdot T^k`

Let $`K` be a commutative ring, $`Z` a (possibly noncommutative) $`K`-algebra,
{forward_lean}`(s : Finset ι)`, and $`\alpha, a : \iota \to K` with every $`a(i)` ($`i \in s`) a
unit in $`K`. If $`T : Z` is annihilated by $`\prod_{i \in s} (X - C(a(i)))` and $`S \cdot T^k` is
annihilated by $`\prod_{i \in s} (X - C(\alpha(i) \cdot a(i)^k))` for all sufficiently large
$`k : \mathbb{N}`, then $`S` is annihilated by $`\prod_{i \in s} (X - C(\alpha(i)))`
({forward}`Polynomial.aeval_prod_X_sub_C_eq_zero_of_mul_pow`).

More generally, the same descent holds for {name}`Polynomial.eval₂` along any ring homomorphism
$`g` from $`K` to $`A` whose image commutes with $`S` and $`T`
({forward}`Polynomial.eval₂_prod_X_sub_C_eq_zero_of_mul_pow`).

The proof works in the $`\#s`-fold tensor power
$`M = \bigotimes_{j : \operatorname{Fin}(\#s)} \operatorname{AdjoinRoot}(q)` where
$`q = \prod_{i \in s} (X - C(a(i)))`. Because $`q` is monic with unit constant term,
{name}`AdjoinRoot` $`q` is a finite $`K`-module in which {name}`AdjoinRoot.root` $`q` is a unit, so
the diagonal tensor $`y = \operatorname{root}(q) \otimes \cdots \otimes \operatorname{root}(q)` is a
unit in the finite $`K`-module $`M`. For $`m \ge 1` above the eventual threshold,
{name}`IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero` yields a polynomial $`p : K[X]` with
$`\operatorname{coeff}(p, 0) = 1` and $`\operatorname{aeval}(y^m, p) = 0`; pushing $`p(y^m) = 0`
into $`Z` via the multilinear evaluation map kills all positive-degree terms and leaves
$`\operatorname{aeval}(S, \prod_{i \in s} (X - C(\alpha(i)))) = 0`.

## Main results

* {forward}`Polynomial.aeval_prod_X_sub_C_eq_zero_of_mul_pow`: descent of
  $`\prod_{i \in s} (X - C(\alpha(i) \cdot a(i)^k))` killing $`S \cdot T^k` eventually in $`k` to
  $`\prod_{i \in s} (X - C(\alpha(i)))` killing $`S`.
* {forward}`Polynomial.eval₂_prod_X_sub_C_eq_zero_of_mul_pow`: the {name}`Polynomial.eval₂` form for
  a ring homomorphism $`g` from $`K` to $`A` whose image commutes with $`S` and $`T`.

## Provenance

Adapted from the source's {name}`Polynomial.aeval` descent lemma and the source's
{name}`Polynomial.eval₂` descent lemma in [src/Lib/General/Algebra/LevelModulus.lean][LevelModulus]
of grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from {forward_lean}`[Field K]`, {forward_lean}`Fin n`,
$`a i \ne 0`, and $`\forall k > 0` to {forward_lean}`[CommRing K]`, arbitrary
{forward_lean}`(s : Finset ι)`, {name}`IsUnit` $`a(i)`, and $`\forall^f k` in {name}`Filter.atTop`.

[LevelModulus]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/LevelModulus.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Finset PiTensorProduct

namespace Polynomial

/-- *Descent of polynomial relations from positive powers.* Let {lean}`K` be a commutative ring,
{lean}`Z` a (possibly noncommutative) {lean}`K`-algebra, {lean}`s : Finset ι`, and
$`\alpha, a : \iota \to K` with {name}`IsUnit` $`a(i)` for every $`i \in s`. If
{lean}`aeval T (∏ i ∈ s, (X - C (a i))) = 0` and
$`\operatorname{aeval}(S \cdot T^k, \prod_{i \in s} (X - C(\alpha(i) \cdot a(i)^k))) = 0` for all
sufficiently large $`k : \mathbb{N}`, then {lean}`aeval S (∏ i ∈ s, (X - C (α i))) = 0`. -/
theorem aeval_prod_X_sub_C_eq_zero_of_mul_pow {K Z ι : Type*} [CommRing K] [Ring Z] [Algebra K Z]
    {s : Finset ι} {α a : ι → K} {S T : Z}
    (hT : aeval T (∏ i ∈ s, (X - C (a i))) = 0)
    (ha : ∀ i ∈ s, IsUnit (a i))
    (hST : ∀ᶠ k in Filter.atTop,
      aeval (S * T ^ k) (∏ i ∈ s, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i ∈ s, (X - C (α i))) = 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hST
  set m : ℕ := max N 1
  -- Build an integral unit in the tensor power of the root algebra.
  set q : K[X] := ∏ i ∈ s, (X - C (a i))
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)
  let R : Type _ := AdjoinRoot q
  have : Module.Finite K R := (AdjoinRoot.powerBasis' hq_monic).finite
  let ξ : R := AdjoinRoot.root q
  have hξ : IsUnit ξ := by
    apply AdjoinRoot.isUnit_root_of_isUnit_coeff_zero
    exact coeff_zero_prod s (fun i ↦ X - C (a i)) ▸
      IsUnit.prod_iff.2 fun i hi ↦ by simpa using (ha i hi).neg
  let e : Fin s.card ≃ s := s.equivFin.symm
  let y : PiTensorProduct K fun _ : Fin s.card ↦ R :=
    tprodMonoidHom K (Pi.constRingHom (Fin s.card) R ξ)
  have hy : IsUnit (y ^ m) :=
    ((hξ.map (Pi.constRingHom (Fin s.card) R)).map (tprodMonoidHom K)).pow m
  obtain ⟨p, hp0, hp⟩ := hy.exists_coeff_zero_eq_one_and_aeval_eq_zero
    (Algebra.IsIntegral.isIntegral (R := K) _)
  -- Evaluate via quotient lifts: `AdjoinRoot.liftAlgHom` requires a commutative target.
  let ev (j : Fin s.card) : R →ₐ[K] Z × K :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval (T, a (e j))) fun r hr ↦
      aeval_eq_zero_of_dvd_aeval_eq_zero (Ideal.mem_span_singleton.1 hr) <| by
        simp [aeval_prod_apply, hT, q, Finset.prod_eq_zero (e j).property]
  let L (j : Fin s.card) : R →ₗ[K] Z :=
    LinearMap.coprod LinearMap.id (Algebra.linearMap K Z) ∘ₗ
      LinearMap.mulLeft K (S, -α (e j)) ∘ₗ (ev j).toLinearMap
  have hL (j : Fin s.card) (k : ℕ) :
      L j (ξ ^ k) = S * T ^ k - algebraMap K Z (α (e j) * a (e j) ^ k) := by
    have hev : ev j ξ = (T, a (e j)) := by
      simp only [ξ, ← AdjoinRoot.mk_X]
      exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans <|
        (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)
    simp [L, hev, sub_eq_add_neg]
  have h_image (k : ℕ) :
      lift (MultilinearMap.mkPiAlgebraFin K s.card Z) (PiTensorProduct.map L (y ^ k)) =
        aeval (S * T ^ k) (∏ i ∈ s, (X - C (α i * a i ^ k))) := by
    have hprod : ∏ i ∈ s, (X - C (α i * a i ^ k)) =
        ∏ j : Fin s.card, (X - C (α (e j) * a (e j) ^ k)) :=
      (Finset.prod_coe_sort s _).symm.trans (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
    simp_rw [y, ← map_pow, hprod]
    simp [hL, ← List.prod_ofFn, map_list_prod, Function.comp_def]
  -- The eventual relations cancel the positive-degree terms of the annihilating polynomial.
  have hk (k : ℕ) : N ≤ (k + 1) * m := by nlinarith [show N ≤ m from le_max_left N 1]
  have hzero : lift (MultilinearMap.mkPiAlgebraFin K s.card Z)
      (PiTensorProduct.map L (aeval (y ^ m) p)) = 0 := by simp [hp]
  rw [aeval_eq_sum_range (p := p) (y ^ m), sum_range_succ'] at hzero
  simp only [map_add, map_sum, map_smul, ← pow_mul, mul_comm m, h_image,
    hN _ (hk _), smul_zero, sum_const_zero, zero_add, hp0, one_smul] at hzero
  simpa [h_image 0] using hzero

/-- *Descent of polynomial relations from positive powers ({name}`eval₂` form).* Let
{lean}`g : K →+* A` be a ring homomorphism from a commutative ring {lean}`K` into a ring {lean}`A`,
let $`S, T : A` commute with the image of {lean}`g`, and let $`\alpha, a : \iota \to K` with
{name}`IsUnit` $`a(i)` for every $`i \in s`. If {lean}`(∏ i ∈ s, (X - C (a i))).eval₂ g T = 0` and
$`\operatorname{eval_2}(g, S \cdot T^k, \prod_{i \in s} (X - C(\alpha(i) \cdot a(i)^k))) = 0` for
all sufficiently large $`k : \mathbb{N}`, then {lean}`(∏ i ∈ s, (X - C (α i))).eval₂ g S = 0`. -/
theorem eval₂_prod_X_sub_C_eq_zero_of_mul_pow {K A ι : Type*} [CommRing K] [Ring A]
    {g : K →+* A} {s : Finset ι} {α a : ι → K} {S T : A}
    (hS_comm : ∀ c : K, Commute (g c) S) (hT_comm : ∀ c : K, Commute (g c) T)
    (hT : (∏ i ∈ s, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i ∈ s, IsUnit (a i))
    (hST : ∀ᶠ k in Filter.atTop,
      (∏ i ∈ s, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i ∈ s, (X - C (α i))).eval₂ g S = 0 := by
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have h_mem (x : K) : g x ∈ Z := by
    simp only [Z, Subring.mem_centralizer_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro c
    exact Commute.map (Commute.all c x) g
  let : Algebra K Z := (g.codRestrict Z h_mem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.property (g c) (Set.mem_range_self c))
  have h_eval (P : K[X]) (x : Z) : eval₂ g x P = 0 ↔ aeval x P = 0 := by
    have h_coe : (aeval x P : A) = eval₂ g x P := hom_eval₂ P _ Z.subtype x
    rw [← h_coe, ZeroMemClass.coe_eq_zero]
  exact (h_eval _ S').2 <| aeval_prod_X_sub_C_eq_zero_of_mul_pow ((h_eval _ T').1 hT) ha
    (hST.mono fun k hk ↦ (h_eval _ (S' * T' ^ k)).1 hk)

end Polynomial

end
