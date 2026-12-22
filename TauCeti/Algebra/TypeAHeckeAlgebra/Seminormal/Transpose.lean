/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Complement
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transposition of the seminormal representations

Let $`K` be a field, $`q : K^x`, $`Q = q^2` and $`g_i = q T_i`. The complement automorphism
{name}`TauCeti.TypeAHeckeAlgebra.complementEquiv` of the Hecke algebra sends $`T_i` to $`-T_i^{-1}`,
that is $`g_i` to $`Q - 1 - g_i`; it exchanges the two eigenvalues $`q` and $`-q^{-1}` of every
generator. This file proves that twisting the seminormal representation
{name}`TauCeti.TypeAHeckeAlgebra.seminormalRep` of a Young diagram $`\mu` by the complement gives
the seminormal representation of the transposed diagram $`\mu^t`, by an explicit diagonal change of
the tableau bases.

Transposing a standard tableau negates the contents of its labels, hence its axial distances, and
the complement turns the diagonal coefficient $`\operatorname{seminormalDiag}(Q, d)` of $`g_i` into
$`Q - 1 - \operatorname{seminormalDiag}(Q, d) = \operatorname{seminormalDiag}(Q, -d)`. The
off-diagonal coefficients $`\operatorname{seminormalOffDiag}(Q, d)` of the seminormal form are not
symmetric under $`d \mapsto -d`, so the vector of a tableau $`U` must be rescaled by the weight
$`\operatorname{seminormalTransposeWeight}(Q, U)`: the product, over the pairs of labels $`j < k`
with $`\operatorname{content}(j) - \operatorname{content}(k) = e > 1`, that is, with $`k` at least
two diagonals below $`j`, of $`-\operatorname{seminormalOffDiag}(Q, e)`, which is
$`-Q [e + 1]_Q [e - 1]_Q / [e]_Q^2`. The map $`\operatorname{seminormalTransposeMap}(Q, \mu)` sends
the vector of $`U` to this weight times the vector of the transposed tableau $`U^t`
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_single`), and it intertwines the
complement twist of the representation of $`\mu` with the representation of $`\mu^t`
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_complementEquiv`).
This holds under the hypothesis $`[d]_Q \ne 0`, $`0 < d < n`, under which both representations are
defined. Under the split-semisimplicity criterion $`[d]_Q \ne 0`, $`0 < d \le n`, every weight is
nonzero and the map is bijective
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_bijective`).

When $`q^{-1} = q`, that is at $`q = \pm1`, the complement is $`T_i \mapsto -T_i`. Through the
identification
{name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra")}`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`
of the Hecke algebra with the group algebra of the symmetric group it is the twist by the sign
character, and the intertwining
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq`)
identifies, in the seminormal bases and under the criterion, the sign twist of the representation of
$`\mu` with the representation of $`\mu^t`. Since the seminormal representations at $`q` and $`-q`
differ by the sign twist $`T_i \mapsto -T_i`
({name}`TauCeti.TypeAHeckeAlgebra.seminormalRep_neg_negEquiv`), the same map identifies the
representation of $`\mu` at $`q` with that of $`\mu^t` at $`-q`
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq_of_eq_neg`).

## Main definitions

* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight`: the rescaling weight of a tableau.
* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap`: the diagonal transposition map
  between the seminormal tableau spaces of $`\mu` and $`\mu^t`.

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap`: the
  weights of a tableau and of the tableau with two consecutive labels exchanged differ by the
  ratio of the two off-diagonal coefficients.
* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_complementEquiv`:
  the transposition map intertwines the complement twist of the seminormal representation of $`\mu`
  with the seminormal representation of $`\mu^t`.
* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight_ne_zero` and
  {forward}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_bijective`: under the
  split-semisimplicity criterion the transposition map is a linear isomorphism.

## References

* A. Ram, _Seminormal representations of Weyl groups and Iwahori-Hecke algebras_, Proc. London
  Math. Soc. 75 (1997), 99–133.
* A. Mathas, _Iwahori–Hecke algebras and Schur algebras of the symmetric group_, University Lecture
  Series 15, AMS (1999), Chapter 3, for the complement involution $`T_i \mapsto -T_i^{-1}` and the
  conjugate partition.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau

variable {K : Type*} [Field K]

/-! ### The rescaling weights -/

section Weight

variable {μ : YoungDiagram}

/-- The factor of a pair of labels $`j < k` with contents differing by
$`e = \operatorname{content}(j) - \operatorname{content}(k)` in
{forward}`seminormalTransposeWeight`: {lean}`-seminormalOffDiag Q e` when $`e > 1`, that is, when
$`k` lies at least two diagonals below $`j`, and $`1` otherwise. -/
def seminormalTransposeFactor (Q : K) (e : ℤ) : K :=
  if 1 < e then -seminormalOffDiag Q e else 1

theorem seminormalTransposeFactor_def (Q : K) (e : ℤ) :
    seminormalTransposeFactor Q e = if 1 < e then -seminormalOffDiag Q e else 1 :=
  (rfl)

/-- The two off-diagonal coefficients at opposite axial distances, each multiplied by the factor
at the other one, are opposite. At $`d > 1` and at $`d < -1` this is the ratio of the off-diagonal
coefficients at {lean}`d` and at $`-d`; at $`|d| \le 1` both sides vanish. -/
theorem seminormalOffDiag_neg_mul_seminormalTransposeFactor (Q : K) (d : ℤ) :
    seminormalOffDiag Q (-d) * seminormalTransposeFactor Q d =
      -(seminormalOffDiag Q d * seminormalTransposeFactor Q (-d)) := by
  simp only [seminormalTransposeFactor_def]
  by_cases hd : d < -1
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), seminormalOffDiag_of_lt_neg_one hd]
    ring
  by_cases hd' : 1 < d
  · rw [ite_eq_left hd', ite_eq_right (by omega), seminormalOffDiag_of_lt_neg_one (by omega)]
    ring
  rw [seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩),
    seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩)]
  ring

/-- The *transposition weight* of a standard tableau {lean}`U`: the product, over the pairs of
labels $`j < k`, of
$`\operatorname{seminormalTransposeFactor}(Q, \operatorname{content}(j) - \operatorname{content}(k))`.
Only the pairs with $`k` at least two diagonals below $`j` contribute a factor other than $`1`,
namely $`-Q [e + 1]_Q [e - 1]_Q / [e]_Q^2` with
$`e = \operatorname{content}(j) - \operatorname{content}(k) > 1`. -/
def seminormalTransposeWeight (Q : K) (U : StandardYoungTableau μ) : K :=
  ∏ p : Fin μ.card × Fin μ.card, if p.1 < p.2 then
    seminormalTransposeFactor Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)
  else 1

theorem seminormalTransposeWeight_def (Q : K) (U : StandardYoungTableau μ) :
    seminormalTransposeWeight Q U = ∏ p : Fin μ.card × Fin μ.card, if p.1 < p.2 then
      seminormalTransposeFactor Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)
    else 1 :=
  (rfl)

/-- *The weights under an exchange of labels.* If the labels {lean}`k` and $`k + 1` of {lean}`U`
have axial distance $`d`, $`|d| \ne 1`, the weights of {lean}`U` and of the tableau with {lean}`k`
and $`k + 1` exchanged are related by
$`\operatorname{seminormalOffDiag}(Q, -d) \cdot w(s_k(U)) = -(\operatorname{seminormalOffDiag}(Q, d) \cdot w(U))`.
-/
theorem seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap (Q : K)
    (U : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card) (h) :
    seminormalOffDiag Q (-axialDistance U.toTableau k hk) *
        seminormalTransposeWeight Q (U.swap k hk h) =
      -(seminormalOffDiag Q (axialDistance U.toTableau k hk) * seminormalTransposeWeight Q U) := by
  obtain ⟨R, hs, hU⟩ := TauCeti.exists_prod_lt_comp_swap
    (fun a b => seminormalTransposeFactor Q
      (labelContent U.toTableau a - labelContent U.toTableau b))
    (a := (⟨k, by omega⟩ : Fin μ.card)) (b := ⟨k + 1, hk⟩)
    (Fin.covBy_of_val_add_one_eq rfl)
  simp only [seminormalTransposeWeight_def, toTableau_swap, labelContent_relabel,
    Equiv.swap_inv]
  rw [hs, hU]
  have key := seminormalOffDiag_neg_mul_seminormalTransposeFactor Q
    (axialDistance U.toTableau k hk)
  simp only [axialDistance_def, neg_sub] at key ⊢
  linear_combination R * key

/-- *The weights are nonzero for $`Q \ne 0` under the split-semisimplicity criterion*
$`[d]_Q \ne 0` for $`0 < d \le n`, $`n` the number of cells: every factor
$`-Q [e + 1]_Q [e - 1]_Q / [e]_Q^2` has $`1 < e < n`. -/
theorem seminormalTransposeWeight_ne_zero {Q : K} (hQ : Q ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent Q d ≠ 0) (U : StandardYoungTableau μ) :
    seminormalTransposeWeight Q U ≠ 0 := by
  rw [seminormalTransposeWeight_def]
  refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
  split_ifs with hp
  · rw [seminormalTransposeFactor_def]
    split_ifs with he
    · rw [neg_ne_zero]
      exact seminormalOffDiag_ne_zero hQ hn
        (by rw [abs_of_pos (by omega)]; exact he) (abs_labelContent_sub_lt_card _ _ _)
    · exact one_ne_zero
  · exact one_ne_zero

end Weight

/-! ### The transposition map -/

section Map

variable (Q : K) (μ : YoungDiagram)

/-- The *transposition map* from the seminormal tableau space of {lean}`μ` to that of the transposed
diagram $`\mu^t`: it sends the vector of a standard tableau $`U` to
$`\operatorname{seminormalTransposeWeight}(Q, U)` times the vector of the transposed tableau $`U^t`.
-/
noncomputable def seminormalTransposeMap :
    (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau μ.transpose → K) :=
  LinearMap.funLeft K K (transposeEquiv μ).symm ∘ₗ
    LinearMap.mulLeft K (seminormalTransposeWeight Q (μ := μ))

variable {Q μ}

/-- The value of the transposition map at a tableau {lean}`V` of shape $`\mu^t` is read off at the
tableau of shape {lean}`μ` whose transpose is {lean}`V`. -/
theorem seminormalTransposeMap_apply (ψ : StandardYoungTableau μ → K)
    (V : StandardYoungTableau μ.transpose) :
    seminormalTransposeMap Q μ ψ V =
      seminormalTransposeWeight Q ((transposeEquiv μ).symm V) * ψ ((transposeEquiv μ).symm V) :=
  (rfl)

/-- The value of the transposition map at a transposed tableau. -/
@[simp]
theorem seminormalTransposeMap_apply_transpose (ψ : StandardYoungTableau μ → K)
    (U : StandardYoungTableau μ) :
    seminormalTransposeMap Q μ ψ U.transpose = seminormalTransposeWeight Q U * ψ U := by
  rw [seminormalTransposeMap_apply, ← transposeEquiv_apply, Equiv.symm_apply_apply]

/-- The transposition map on the tableau basis: the vector of {lean}`U` goes to its weight times the
vector of $`U^t`. -/
theorem seminormalTransposeMap_single (U : StandardYoungTableau μ) :
    seminormalTransposeMap Q μ (Pi.single U 1) =
      seminormalTransposeWeight Q U • Pi.single U.transpose 1 := by
  funext V
  obtain ⟨W, rfl⟩ := (transposeEquiv μ).surjective V
  rw [transposeEquiv_apply, seminormalTransposeMap_apply_transpose, Pi.smul_apply, smul_eq_mul]
  by_cases hW : W = U
  · subst hW
    simp
  · have hW' : W.transpose ≠ U.transpose := fun h' =>
      hW ((transposeEquiv μ).injective (by simpa only [transposeEquiv_apply] using h'))
    rw [Pi.single_eq_of_ne hW, Pi.single_eq_of_ne hW', mul_zero, mul_zero]

/-- The transposition map is bijective as soon as every weight is nonzero, in particular for
$`Q \ne 0` under the split-semisimplicity criterion
({name}`TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight_ne_zero`). -/
theorem seminormalTransposeMap_bijective
    (hw : ∀ U : StandardYoungTableau μ, seminormalTransposeWeight Q U ≠ 0) :
    Function.Bijective (seminormalTransposeMap Q μ) := by
  refine ⟨fun ψ φ h => funext fun U => ?_, fun φ => ⟨fun U => (seminormalTransposeWeight Q U)⁻¹ *
    φ U.transpose, funext fun V => ?_⟩⟩
  · have := congrFun h U.transpose
    rw [seminormalTransposeMap_apply_transpose, seminormalTransposeMap_apply_transpose] at this
    exact mul_left_cancel₀ (hw U) this
  · obtain ⟨U, rfl⟩ := (transposeEquiv μ).surjective V
    rw [transposeEquiv_apply, seminormalTransposeMap_apply_transpose, mul_inv_cancel_left₀ (hw U)]

end Map

/-! ### Transposition of the seminormal representations -/

section Representation

variable {q : Kˣ} {μ : YoungDiagram}

/-- The transposition map intertwines the complement twist of a generator with the generator. -/
private theorem seminormalTransposeMap_seminormalRep_complementEquiv_T
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) (ψ : StandardYoungTableau μ → K) :
    seminormalTransposeMap ((q : K) ^ 2) μ
        (seminormalRep q μ hμ (complementEquiv q μ.card (T q i)) ψ) =
      seminormalRep q μ.transpose
        (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) (YoungDiagram.card_transpose μ).symm
          (T q i))
        (seminormalTransposeMap ((q : K) ^ 2) μ ψ) := by
  have hQ : (q : K) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hi : (i : ℕ) + 1 < μ.card := by omega
  funext V
  obtain ⟨U, rfl⟩ := (transposeEquiv μ).surjective V
  have hiT : (i : ℕ) + 1 < μ.transpose.card := by rw [YoungDiagram.card_transpose]; exact hi
  have hdT : axialDistance U.transpose.toTableau i hiT = -axialDistance U.toTableau i hi := by
    rw [transpose_toTableau, axialDistance_transpose]
  have hA := seminormalDiag_add_seminormalDiag_neg hQ
    (additiveContent_axialDistance_ne_zero hQ hμ U i hi)
  rw [complementEquiv_T, cast_T, map_sub, AlgHom.commutes, transposeEquiv_apply]
  simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, seminormalTransposeMap_apply_transpose, seminormalRep_T_apply, Fin.val_cast, hdT]
  have hqinv : (q : K) * ↑q⁻¹ = 1 := q.mul_inv
  set w := seminormalTransposeWeight ((q : K) ^ 2) U
  by_cases hd : |axialDistance U.toTableau i hi| = 1
  · simp only [abs_neg, hd, ↓reduceDIte]
    linear_combination (-(w * ψ U) * ↑q⁻¹) * hA + (-(w * ψ U) * ↑q) * hqinv
  · rw [dite_eq_right hd, dite_eq_right (by rwa [abs_neg]), ← transpose_swap U i hi hd,
      seminormalTransposeMap_apply_transpose]
    have key := seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap ((q : K) ^ 2) U i hi hd
    linear_combination (-(w * ψ U) * ↑q⁻¹) * hA + (-(w * ψ U) * ↑q) * hqinv +
      (-(↑q⁻¹ : K) * ψ (U.swap i hi hd)) * key

/-- *Transposition of the seminormal representations.* Twisting the seminormal representation of
{lean}`μ` by the complement automorphism $`T_i \mapsto -T_i^{-1}` gives the seminormal
representation of the transposed diagram $`\mu^t`: the transposition map intertwines the two actions
of the Hecke algebra, identified on {lean}`μ.card` and $`\operatorname{card}(\mu^t)` strands. -/
theorem seminormalTransposeMap_comp_seminormalRep_complementEquiv
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (x : TypeAHeckeAlgebra K q μ.card) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (complementEquiv q μ.card x) =
      seminormalRep q μ.transpose
          (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
          (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q)
            (YoungDiagram.card_transpose μ).symm x) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := μ.card) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact LinearMap.ext (seminormalTransposeMap_seminormalRep_complementEquiv_T hμ i)
  | algebraMap r =>
    refine LinearMap.ext fun ψ => ?_
    simp only [AlgEquiv.commutes, AlgHom.commutes, LinearMap.comp_apply,
      Module.algebraMap_end_apply, map_smul]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    refine LinearMap.ext fun ψ => ?_
    have hx' := LinearMap.congr_fun hx
    have hy' := LinearMap.congr_fun hy
    simp only [LinearMap.comp_apply] at hx' hy'
    simp only [map_mul, mul_apply_eq_comp, LinearMap.comp_apply, hx', hy']

/-- *The sign twist at $`q = \pm1`.* When $`q^{-1} = q`, the complement automorphism is
$`T_i \mapsto -T_i`, the twist by the sign character of the symmetric group, and the transposition
map turns the action of $`T_i` on the seminormal representation of {lean}`μ` into the action of
$`-T_i` on that of $`\mu^t`. -/
theorem seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq (hq : ((q⁻¹ : Kˣ) : K) = q)
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (T q i) =
      -(seminormalRep q μ.transpose
          (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
          (T q (Fin.cast (by rw [YoungDiagram.card_transpose]) i)) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ) := by
  have hT : complementEquiv q μ.card (T q i) = -T q i := by simp [complementEquiv_T, hq]
  have h := seminormalTransposeMap_comp_seminormalRep_complementEquiv hμ
    (complementEquiv q μ.card (T q i))
  rw [complementEquiv_complementEquiv, hT, map_neg, cast_T] at h
  simpa using h

/-- *The sign twist at $`q = \pm1`, as a change of parameter.* When $`q^{-1} = q`, the seminormal
representations at {lean}`q` and at $`q' = -q` have the same parameter $`Q = q^2`, and the
transposition map turns the action of $`T_i` on the seminormal representation of {lean}`μ` at
{lean}`q` into the action of $`T_i` on that of $`\mu^t` at {lean}`q'`. At $`q = -1` this compares
the representation of {lean}`μ` at $`-1` with that of $`\mu^t` at $`1`. -/
theorem seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq_of_eq_neg
    (hq : ((q⁻¹ : Kˣ) : K) = q) {q' : Kˣ} (hq' : q' = -q)
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (hμ' : ∀ d : ℕ, 0 < d → d < μ.transpose.card → additiveContent ((q' : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (T q i) =
      seminormalRep q' μ.transpose hμ'
          (T q' (Fin.cast (by rw [YoungDiagram.card_transpose]) i)) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ := by
  subst hq'
  rw [seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq hq hμ i,
    ← seminormalRep_neg_negEquiv (μ := μ.transpose) (hμ' := hμ'), negEquiv_T, map_neg,
    LinearMap.neg_comp, neg_neg]

end Representation

end TauCeti.TypeAHeckeAlgebra
