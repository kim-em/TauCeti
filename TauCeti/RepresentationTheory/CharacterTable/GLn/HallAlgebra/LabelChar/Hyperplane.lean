/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Annihilator
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Hyperplane
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperplane character sums annihilate label idempotents

Let $`l : n \to k` be nonzero and let $`N = \operatorname{hyperplaneFixingSubgroup}(l)` be the group
of invertible matrices $`1 + v l^T`, which fix the hyperplane $`l \cdot x = 0` pointwise. Let
$`K \supseteq k` be algebraically closed and let $`T`, a {name}`MulChar` from $`K` to $`\mathbb{C}`,
be injective on the roots of unity of order $`|k|^{\deg P} - 1` for every irreducible $`P \in k[X]`
of degree at most $`|n|`. If $`\chi`, a {name}`MulChar` from $`k` to $`\mathbb{C}`, is the character
$`\operatorname{thetaChar}(T, |k| - 1, a)` named by $`a \in k^x` and $`a` is not a root of $`c`,
then the character sum $`\sum_{h \in N} \chi^{-1}(\det h)\, h` times the label idempotent
$`e_c = \operatorname{labelIdempotent}(T, n, c)` is zero in $`\mathbb{C}[\operatorname{GL} n k]`. So
$`e_c` kills every vector on which $`N` acts by $`\chi \circ \det`.

For finitely many finite fields $`(k_w)_{w \in \iota}` and a tuple $`c` of polynomials, it follows
that if $`\chi^M = 1` and $`c_w` has no root $`x` with $`x^M = 1`, then a pure tensor in
$`\mathbb{C}[\prod_v \operatorname{GL} n (k_v)]` whose factor at $`w` is such a hyperplane character
sum kills the tuple element $`\bigotimes_v e_{c_v}`: the character $`\chi` is named by a unit $`a`
with $`a^M = 1`.

## Main results

* {forward}`TauCeti.HallAlgebra.subgroupCharSum_hyperplaneFixingSubgroup_mul_labelIdempotent_eq_zero`.
* {forward}`TauCeti.HallAlgebra.piTensor_mul_tupleIdempotent_eq_zero`: the version for tuple
  elements.

## Implementation notes

The proof assembles results already available. When $`c` is a label of degree $`|n|`, $`e_c` is the
primitive central idempotent of an irreducible representation with character $`\Xi_c`, so the
product vanishes iff $`\sum_{h \in N} \chi^{-1}(\det h)\, \Xi_c(h) = 0`
({name}`Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff`). Through
{name}`Matrix.GeneralLinearGroup.toLin`, $`N` is the pointwise fixer of the kernel of
$`x \mapsto l \cdot x`, so the sum is a multiple of the average
{name (full := TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup)}`expect_ofEnd_mul_inv_det_fixingSubgroup`,
a value of the rank-one adjoint $`\partial_{1, \chi \circ \det} \Xi_c`, which vanishes by
{name (full := TauCeti.HallAlgebra.mulAdjoint_rankPart_detChar_labelChar_eq_zero)}`mulAdjoint_rankPart_detChar_labelChar_eq_zero`.
In representation-theoretic terms: the irreducible representation with character $`\Xi_c` has no
nonzero vector on which $`N` acts by $`\chi \circ \det`.

## Formalization source

The source's hyperplane-sum lemma for label idempotents in
[grh/src/Lib/LocalGL/Green/LabelCharacters.lean][LabelCharacters] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), also ported in TauCetiProject/TauCeti#49637 by sqrt-of-2. The tuple version is
adapted from the source's tuple lemma for hyperplane sums in
[grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean][LabelsAndIndexTypes].

[LabelCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Green/LabelCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LabelsAndIndexTypes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean
-/

public section

open Polynomial TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti.HallAlgebra

section Label

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- Let {lean}`K` be algebraically closed and let {lean}`T : MulChar K ℂ` be injective on
$`\{x \in K \mid x^{|k|^{\deg P} - 1} = 1\}` for every irreducible $`P \in k[X]` of degree at most
$`|n|`. Let {lean}`χ : MulChar k ℂ` agree with $`\operatorname{thetaChar}(T, |k| - 1, a)` for some
$`a \ne 0` with $`c(a) \ne 0`, and let $`l : n \to k` be nonzero. Then the sum of
$`\chi^{-1}(\det h)\, h` over $`h \in \operatorname{hyperplaneFixingSubgroup}(l)`, times the label
idempotent {lean}`labelIdempotent T n c`, is zero. -/
theorem subgroupCharSum_hyperplaneFixingSubgroup_mul_labelIdempotent_eq_zero [IsAlgClosed K]
    (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ P : k[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    {a : k} (ha : a ≠ 0) (χ : MulChar k ℂ)
    (hχ : ∀ x : k, χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x))
    {c : k[X]} (h_eval : c.eval a ≠ 0) {l : n → k} (hl : l ≠ 0)
    [Fintype (hyperplaneFixingSubgroup l)] :
    subgroupCharSum ((χ⁻¹ : MulChar k ℂ).toMonoidHom.comp
        ((Units.coeHom k).comp _root_.Matrix.GeneralLinearGroup.det))
        (hyperplaneFixingSubgroup l) * labelIdempotent T n c = 0 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  by_cases hc : SecondMoment.IsLabel c ∧ c.natDegree = Fintype.card n
  swap
  · rcases not_and_or.mp hc with hc | hc
    · rw [labelIdempotent_eq_zero_of_not_isLabel T hc, mul_zero]
    · rw [labelIdempotent_eq_zero_of_natDegree_ne T hc, mul_zero]
  obtain ⟨hlab, hn⟩ := hc
  have hlab' := SecondMoment.isLabel_iff.mp hlab
  obtain ⟨d, ρ, hρ, hchar⟩ := mem_irreducibleCharacters_iff.mp
    (toClassFunction_labelChar_mem_irreducibleCharacters T
      (fun P hP hPc ↦ hT P hP (hn ▸ natDegree_le_of_dvd hPc hlab.monic.ne_zero))
      hlab'.2.1 hlab'.2.2 hn.symm)
  have he : labelIdempotent T n c = Representation.primitiveCentralIdempotent ρ := by
    rw [labelIdempotent_of_isLabel T hlab hn, ← ρ.classFunctionIdempotent_ofCharacter]
    exact congrArg _ (Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, hchar]))
  rw [he, Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff, hchar]
  -- Transport the sum to the pointwise fixer of `ker (l ⬝ᵥ ·)` in `(Module.End k (n → k))ˣ`.
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
  have hw : ∃ w : n → k, l ⬝ᵥ w = 1 :=
    ⟨Pi.single i (l i)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hi]⟩
  set φ := dotProductEquiv k n l
  have hφ : φ ≠ 0 := (map_ne_zero_iff _ (dotProductEquiv k n).injective).mpr hl
  let e : hyperplaneFixingSubgroup l ≃
      fixingSubgroup (Module.End k (n → k))ˣ (LinearMap.ker φ : Set (n → k)) :=
    _root_.Matrix.GeneralLinearGroup.toLin.toEquiv.subtypeEquiv fun _ ↦
      (toLin_mem_fixingSubgroup_ker_iff hw).symm
  let : Fintype (fixingSubgroup (Module.End k (n → k))ˣ (LinearMap.ker φ : Set (n → k))) :=
    Fintype.ofEquiv _ e
  -- The average over the fixer is a value of `∂_{1, χ ∘ det} Ξ_c`, which vanishes.
  have hT1 : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1} := by
    simpa using hT (X - C a) (irreducible_X_sub_C a)
      (by rw [natDegree_X_sub_C]; exact Fintype.card_pos_iff.mpr ⟨i⟩)
  have h_adj := mulAdjoint_rankPart_detChar_labelChar_eq_zero T ha χ hχ hT1 hlab'.2.2 h_eval
  rw [mulAdjoint_rankPart_left, ite_eq_left rfl] at h_adj
  have h_avg := expect_ofEnd_mul_inv_det_fixingSubgroup hφ χ (labelChar T c)
  rw [h_adj, zero_apply] at h_avg
  refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).trans
    (by rw [← Fintype.card_smul_expect, h_avg, smul_zero])
  rw [mul_comm]
  simp [e, Matrix.toLin'_apply']

end Label

section Tuple

variable {ι : Type*} [Fintype ι] {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- Let {lean}`K w` be algebraically closed and let {lean}`T w` be injective on the
$`(|k(w)|^{\deg P} - 1)`-th roots of unity for irreducible $`P \in (k w)[X]` of degree at most
$`|n|`, at one place {lean}`w`. Let $`\chi^M = 1`, and let {lean}`c w` have no root {lean}`x` with
$`x^M = 1`. If the factor {lean}`x w` of a pure tensor $`\bigotimes_v x(v)` is the sum of
$`\chi^{-1}(\det h)\, h` over $`h \in \operatorname{hyperplaneFixingSubgroup}(l)` with $`l \ne 0`,
then $`\left(\bigotimes_v x(v)\right) \cdot \operatorname{tupleIdempotent}(T, n, c) = 0`. -/
theorem piTensor_mul_tupleIdempotent_eq_zero (T : ∀ w, MulChar (K w) ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {w : ι} [IsAlgClosed (K w)]
    (hT : ∀ P : (k w)[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    {M : ℕ} {c : ∀ w, (k w)[X]} (hc : ∀ x : k w, x ^ M = 1 → ¬(c w).IsRoot x)
    {χ : MulChar (k w) ℂ} (hχ : χ ^ M = 1) {l : n → k w} (hl : l ≠ 0)
    [Fintype (hyperplaneFixingSubgroup l)] {x : ∀ v, MonoidAlgebra ℂ (GL n (k v))}
    (hx : x w = subgroupCharSum ((χ⁻¹ : MulChar (k w) ℂ).toMonoidHom.comp
        ((Units.coeHom (k w)).comp _root_.Matrix.GeneralLinearGroup.det))
        (hyperplaneFixingSubgroup l)) :
    MonoidAlgebra.piTensor x * tupleIdempotent T n c = 0 := by
  obtain ⟨i, -⟩ := Function.ne_iff.mp hl
  have hT' := MulChar.eq_one_of_injOn_rootsOfUnity (by
    simpa using hT X irreducible_X (by rw [natDegree_X]; exact Fintype.card_pos_iff.mpr ⟨i⟩))
  set a := (T w).thetaCharMulEquiv hT' χ
  have ha : (a : k w) ^ M = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ, map_one, Units.val_one]
  rw [tupleIdempotent_def]
  refine MonoidAlgebra.piTensor_mul_eq_zero w ?_
  rw [hx]
  exact subgroupCharSum_hyperplaneFixingSubgroup_mul_labelIdempotent_eq_zero (T w) hT a.ne_zero χ
    (fun y ↦ ((T w).thetaChar_thetaCharMulEquiv hT' χ y).symm) (hc _ ha) hl

end Tuple

end TauCeti.HallAlgebra
