/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.StateFieldProduct
public import TauCeti.Algebra.Vertex.Borcherds.Field
import TauCeti.Algebra.BigOperators.Finprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer field products and the Borcherds identity

Let $`A` of type {name}`TauCeti.FormalVertexAxioms` over $`R` and $`V` be a formal vertex algebra
over a commutative ring $`R`. Under unique divisibility {name}`HasUniqueDiv` $`V` (satisfied in
particular by every $`\mathbb{Q}`-module), {name}`TauCeti.FormalVertexAxioms.field_ncoeff_apply`
(from {module}`TauCeti.Algebra.Vertex.StateFieldProduct`) identifies the state–field map on every
integer mode product $`(a_{(n)} b)` ($`n : \mathbb{Z}`) with the $`n`-th field product
$`\operatorname{nthProduct}(n, \operatorname{field}_A(a), \operatorname{field}_A(b))`. From this and
the field-level Borcherds identity ({module}`TauCeti.Algebra.Vertex.Borcherds.Field`), we deduce the
Borcherds commutator and iterate formulas and the state-level Borcherds identity.

## Main results

* {forward}`TauCeti.FormalVertexAxioms.lie_ncoeff_field_eq_sum`: the Borcherds commutator formula
  $`[a_{(m)}, b_{(n)}] = \sum_{j < N} \binom{m}{j} (a_{(j)} b)_{(m+n-j)}`, its $`m = 0`
  specialization {forward}`TauCeti.FormalVertexAxioms.lie_ncoeff_zero_field`
  ($`[a_{(0)}, b_{(n)}] = (a_{(0)} b)_{(n)}`), and the derivation identity
  {forward}`TauCeti.FormalVertexAxioms.ncoeff_zero_field_ncoeff_apply`.
* {forward}`TauCeti.FormalVertexAxioms.ncoeff_field_ncoeff_apply_apply_eq_sum`: the Borcherds
  iterate formula for $`((a_{(n)} b)_(q_)) c`.
* {forward}`TauCeti.FormalVertexAxioms.borcherds_finsum`,
  {forward}`TauCeti.FormalVertexAxioms.borcherds`, and
  {forward}`TauCeti.FormalVertexAxioms.exists_borcherds`: the full three-parameter Borcherds
  identity for all $`m, n, q : \mathbb{Z}` under {name}`HasUniqueDiv` $`V`, deduced from the
  field-level identity {name}`VertexOperator.IsLocalOfOrder.borcherds_finsum`.

## References

* R. E. Borcherds, _Vertex algebras, Kac-Moody algebras, and the Monster_, Proc. Nat. Acad. Sci.
  U.S.A. 83 (1986), 3068–3071, §4.
* V. Kac, _Vertex Algebras for Beginners_, 2nd ed., §4.5 (Theorem 4.5, state–field correspondence
  for $`n`-th products) and §4.8 (Theorem 4.8, the Borcherds identity).
* H. Li, _Local systems of vertex operators, vertex superalgebras and modules_, J. Pure Appl.
  Algebra 109 (1996), 143–195, Proposition 3.2.7.
* E. Frenkel, D. Ben-Zvi, _Vertex Algebras and Algebraic Curves_, 2nd ed., §3.2–3.3.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti

namespace FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (A : FormalVertexAxioms R V)

/-! ### Borcherds commutator and iterate formulas -/

/-- *Borcherds commutator formula.* For any cutoff $`N : \mathbb{N}` above which $`a_{(j)} b = 0`,
$`[a_{(m)}, b_{(n)}] = \sum_{j < N} \binom{m}{j} (a_{(j)} b)_{(m+n-j)}`. -/
theorem lie_ncoeff_field_eq_sum [HasUniqueDiv V] (a b : V) (m n : ℤ) {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((A.field a)[[(j : ℤ)]]) b = 0) :
    ⁅(A.field a)[[m]], (A.field b)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (A.field (((A.field a)[[(j : ℤ)]]) b))[[m + n - j]] := by
  obtain ⟨L, hL⟩ := A.exists_isLocalOfOrder a b
  rw [(hL.mono (le_max_right N L)).lie_ncoeff_eq_sum_nthProduct m n]
  simp_rw [← A.field_ncoeff_apply]
  symm
  refine sum_subset (range_mono (le_max_left N L)) fun j _ hj ↦ ?_
  simp [hN j (by simp only [mem_range] at hj; omega)]

/-- The commutator of the $`0`-th mode $`a_{(0)}` with $`b_{(n)}` is
$`[a_{(0)}, b_{(n)}] = (a_{(0)} b)_{(n)}`.
-/
@[simp]
theorem lie_ncoeff_zero_field [HasUniqueDiv V] (a b : V) (n : ℤ) :
    ⁅(A.field a)[[0]], (A.field b)[[n]]⁆ = (A.field (((A.field a)[[0]]) b))[[n]] := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  rw [A.lie_ncoeff_field_eq_sum a b 0 n (N := N + 1) (fun j hj ↦ hN j (by omega)), sum_range_succ']
  simp

/-- The $`0`-th mode $`a_{(0)}` is a derivation of every {lean}`n`-th product ($`n : \mathbb{Z}`):
$`a_{(0)} (b_{(n)} c) = (a_{(0)} b)_{(n)} c + b_{(n)} (a_{(0)} c)`. At $`n = 0` this is the Leibniz
identity for $`{}_{(0)}`. -/
theorem ncoeff_zero_field_ncoeff_apply [HasUniqueDiv V] (a b c : V) (n : ℤ) :
    ((A.field a)[[0]]) (((A.field b)[[n]]) c) =
      ((A.field (((A.field a)[[0]]) b))[[n]]) c +
        ((A.field b)[[n]]) (((A.field a)[[0]]) c) := by
  have h := LinearMap.congr_fun (A.lie_ncoeff_zero_field a b n) c
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at h

/-- *Borcherds iterate formula.* Mode expansion of $`((a_{(n)} b)_(q_)) c` for any
$`n, q : \mathbb{Z}`. -/
theorem ncoeff_field_ncoeff_apply_apply_eq_sum [HasUniqueDiv V] (a b c : V) (n q : ℤ) {K : ℕ}
    (ha : ∀ j : ℕ, K ≤ j → ((A.field a)[[(j : ℤ)]]) c = 0)
    (hb : ∀ j : ℕ, K ≤ j → ((A.field b)[[q + j]]) c = 0) :
    ((A.field (((A.field a)[[n]]) b))[[q]]) c =
      ∑ j ∈ range K, (-1 : ℤ) ^ j • Ring.choose n j •
        (((A.field a)[[n - j]]) (((A.field b)[[q + j]]) c) -
          Int.negOnePow n • ((A.field b)[[n + q - j]]) (((A.field a)[[(j : ℤ)]]) c)) := by
  rw [A.field_ncoeff_apply, ncoeff_nthProduct_apply_eq_sum n (A.field a) (A.field b) q c ha hb]

/-! ### The full Borcherds identity -/

/-- *The Borcherds identity* in {name}`finsum` form: for all states $`a, b, c : V` and
$`m, n, r : \mathbb{Z}`, $`\sum_{i \in \mathbb{N}} \binom{m}{i} (a_{(n+i)} b)_{(m+r-i)} c =`
$`\sum_{i \in \mathbb{N}} (-1)^i \binom{n}{i} \left(a_{(m+n-i)} (b_{(r+i)} c) - (-1)^n b_{(n+r-i)} (a_{(m+i)} c)\right)`.
-/
theorem borcherds_finsum [HasUniqueDiv V] (a b c : V) (m n r : ℤ) :
    (∑ᶠ i : ℕ, Ring.choose m i • ((A.field (((A.field a)[[n + i]]) b))[[m + r - i]]) c) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((A.field a)[[m + n - i]]) (((A.field b)[[r + i]]) c) -
          (n.negOnePow : ℤ) • ((A.field b)[[n + r - i]]) (((A.field a)[[m + i]]) c)) :=
  let ⟨_, h⟩ := A.exists_isLocalOfOrder a b
  by simpa only [A.field_ncoeff_apply] using h.borcherds_finsum c m n r

/-- *The Borcherds identity.* For any states $`a, b, c : V`, any modes $`m, n, q : \mathbb{Z}`, and
any cutoffs $`K, L : \mathbb{N}` with $`a_{(m+j)} c = 0` and $`b_(q_{+j)} c = 0` for $`K \le j` and
$`a_{(n+j)} b = 0` for $`L \le j`,
$`\sum_{j < K} (-1)^j \binom{n}{j} \left(a_{(m+n-j)} (b_{(q+j)} c) - (-1)^n b_{(n+q-j)} (a_{(m+j)} c)\right) = \sum_{j < L} \binom{m}{j} \left((a_{(n+j)} b)_{(m+q-j)} c\right)`.
-/
theorem borcherds [HasUniqueDiv V] (a b c : V) (m n q : ℤ) {K L : ℕ}
    (ha : ∀ j : ℕ, K ≤ j → ((A.field a)[[m + j]]) c = 0)
    (hb : ∀ j : ℕ, K ≤ j → ((A.field b)[[q + j]]) c = 0)
    (hab : ∀ j : ℕ, L ≤ j → ((A.field a)[[n + j]]) b = 0) :
    ∑ j ∈ range K, (-1 : ℤ) ^ j • Ring.choose n j •
        (((A.field a)[[m + n - j]]) (((A.field b)[[q + j]]) c) -
          Int.negOnePow n • ((A.field b)[[n + q - j]]) (((A.field a)[[m + j]]) c)) =
      ∑ j ∈ range L, Ring.choose m j •
        ((A.field (((A.field a)[[n + j]]) b))[[m + q - j]]) c := by
  have h := (A.borcherds_finsum a b c m n q).symm
  rw [finsum_eq_sum_range_of_forall_eq_zero (K := K) fun j hj ↦ by simp [ha j hj, hb j hj],
    (finsum_eq_sum_range_of_forall_eq_zero (K := L) fun j hj ↦ by simp [hab j hj])] at h
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul, Units.smul_def]

/-- *Existence form of the Borcherds identity*, producing a common finite cutoff $`K : \mathbb{N}`
for all three mode sequences from field truncation. -/
theorem exists_borcherds [HasUniqueDiv V] (a b c : V) (m n q : ℤ) :
    ∃ K : ℕ,
      (∀ j : ℕ, K ≤ j → ((A.field a)[[m + j]]) c = 0) ∧
      (∀ j : ℕ, K ≤ j → ((A.field b)[[q + j]]) c = 0) ∧
      (∀ j : ℕ, K ≤ j → ((A.field a)[[n + j]]) b = 0) ∧
      ∑ j ∈ range K, (-1 : ℤ) ^ j • Ring.choose n j •
          (((A.field a)[[m + n - j]]) (((A.field b)[[q + j]]) c) -
            Int.negOnePow n • ((A.field b)[[n + q - j]]) (((A.field a)[[m + j]]) c)) =
        ∑ j ∈ range K, Ring.choose m j •
          ((A.field (((A.field a)[[n + j]]) b))[[m + q - j]]) c := by
  obtain ⟨K₁, hK₁⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero c m
  obtain ⟨K₂, hK₂⟩ := (A.field b).exists_forall_ncoeff_add_apply_eq_zero c q
  obtain ⟨K₃, hK₃⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b n
  have ha : ∀ j : ℕ, max K₁ (max K₂ K₃) ≤ j → ((A.field a)[[m + j]]) c = 0 :=
    fun j hj ↦ hK₁ j (by omega)
  have hb : ∀ j : ℕ, max K₁ (max K₂ K₃) ≤ j → ((A.field b)[[q + j]]) c = 0 :=
    fun j hj ↦ hK₂ j (by omega)
  have hab : ∀ j : ℕ, max K₁ (max K₂ K₃) ≤ j → ((A.field a)[[n + j]]) b = 0 :=
    fun j hj ↦ hK₃ j (by omega)
  exact ⟨_, ha, hb, hab, A.borcherds a b c m n q ha hb hab⟩

end FormalVertexAxioms

end TauCeti
