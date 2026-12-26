/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.GroupTheory.Perm.Parabolic
import scripts.DocRoles

set_option doc.verso true

/-!
# Shuffle crossings span the quiver Hecke algebra over a concatenation

Let $`\iota : R_n \otimes R_m \to R_{n+m}` be the concatenation map of finite-colour quiver Hecke
algebras ({name}`TauCeti.KLR.QuiverHeckeAlgebra.concat`). The minimal left coset representatives of
the parabolic subgroup $`S_n \times S_m` of $`S_{n+m}` are the $`(n, m)`-shuffles $`u`, the
permutations increasing on $`\{0, \ldots, n - 1\}` and on $`\{n, \ldots, n + m - 1\}`
({name}`TauCeti.isMinimalCosetRep_blockParabolicSet_iff`). Fix a reduced expression
{forward_lean}`û` of each shuffle $`u`. This file proves that

$`R_{n+m} = \sum_u \psi_{\hat{u}} \iota(R_n \otimes R_m)`,

so $`R_{n+m}` is generated as a right $`R_n \otimes R_m`-module through $`\iota` by the elements
$`\psi_{\hat{u}}`, one for each of the $`\operatorname{binom}(n + m, n)` shuffles
({forward}`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_concat_eq_top` and
{forward}`TauCeti.KLR.QuiverHeckeAlgebra.exists_sum_psi_mul_concat_eq`). Since $`\iota` is
multiplicative, multiplying on the right by the idempotent
$`e(\nu, \nu') = \iota(e_{\nu} \otimes e_{\nu}')` of a pair of content blocks shows that the
$`\psi_{\hat{u}} e(\nu, \nu')` generate $`R(\nu + \nu')e(\nu, \nu')` as a right
$`R(\nu) \otimes R(\nu')`-module. These are the generators of the basis of
$`R(\nu + \nu')e(\nu, \nu')` over $`R(\nu) \otimes R(\nu')` (Khovanov–Lauda, Proposition 2.16);
their independence needs the basis theorem. The cyclotomic version is
{name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Spanning")}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_psi_mul_concat_eq_top`.

## Implementation notes

The proof applies straightening
({name}`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_monomial_mul_e_eq_top`) to the reduced
expressions $`\hat{u} \hat{v}` of the permutations $`w = uv` with $`u` a shuffle and
$`v \in S_n \times S_m`, where $`\hat{v}` uses only the crossings inside the two blocks. Lengths add
along this factorization ({name}`CoxeterSystem.length_mul_of_isMinimalCosetRep`), so
$`\hat{u} \hat{v}` is reduced, and $`\psi_{\hat{v}} y^a e(i)` lies in the image of $`\iota`. Only
the presentation is used.

## References

* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  Proposition 2.16.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open scoped TensorProduct

open MvPolynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- A crossing inside one of the two blocks lies in the image of concatenation. -/
theorem psi_mem_range_concat {r : Fin (n + m - 1)} (hr : r ∈ blockParabolicSet n m) :
    psi (P := P) r ∈ (concat P n m).range := by
  rcases mem_blockParabolicSet.mp hr with hr | hr
  · refine (AlgHom.mem_range _).mpr ⟨psi ⟨r, by omega⟩ ⊗ₜ 1, ?_⟩
    rw [concat_tmul, map_one, mul_one, blockMap_psi]
    exact congrArg psi (Fin.ext (by simp))
  · refine (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ psi ⟨r - n, by omega⟩, ?_⟩
    rw [concat_tmul, map_one, one_mul, blockMap_psi]
    exact congrArg psi (Fin.ext (by simp; omega))

/-- Every dot lies in the image of concatenation. -/
theorem y_mem_range_concat (r : Fin (n + m)) : y (P := P) r ∈ (concat P n m).range := by
  rcases Nat.lt_or_ge r n with hr | hr
  · refine (AlgHom.mem_range _).mpr ⟨y ⟨r, hr⟩ ⊗ₜ 1, ?_⟩
    rw [concat_tmul, map_one, mul_one, blockMap_y]
    exact congrArg y (Fin.ext (by simp))
  · refine (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ y ⟨r - n, by omega⟩, ?_⟩
    rw [concat_tmul, map_one, one_mul, blockMap_y]
    exact congrArg y (Fin.ext (by simp; omega))

/-- Every sequence idempotent is the concatenation of the idempotents of its two blocks. -/
theorem e_mem_range_concat (i : Fin (n + m) → I) : e (P := P) i ∈ (concat P n m).range :=
  (AlgHom.mem_range _).mpr ⟨e (fun r ↦ i (Fin.castAdd m r)) ⊗ₜ e (fun r ↦ i (Fin.natAdd n r)), by
    rw [concat_e_tmul_e, Fin.append_castAdd_natAdd]⟩

/-- Every diagonal element lies in the image of concatenation. -/
theorem diagonal_mem_range_concat (f : (Fin (n + m) → I) → k) :
    diagonal (P := P) f ∈ (concat P n m).range := by
  rw [diagonal_def]
  exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (e_mem_range_concat i) _

/-- *Shuffle crossings span over the concatenation.* For any choice of reduced expressions
$`\omega u` of the $`(n, m)`-shuffles $`u`, the minimal left coset representatives of
$`S_n \times S_m` in $`S_{n+m}`, the elements $`\psi_{\omega u} \iota(x)`, $`x \in R_n \otimes R_m`,
span $`R_{n+m}` over the coefficient ring. -/
theorem span_psi_mul_concat_eq_top (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Submodule.span k {z : QuiverHeckeAlgebra P (n + m) |
      ∃ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
        ∃ x, ((ω u).map psi).prod * concat P n m x = z} = ⊤ := by
  set cs := permCoxeterSystem (n + m)
  set J := blockParabolicSet n m
  -- Spell each element of `Sₙ × Sₘ` by a reduced word with letters inside the two blocks.
  choose ω' hω'red hω'J hω'prod using fun v : cs.parabolic J ↦
    cs.exists_isReduced_wordProd_eq_of_mem_parabolic v.property
  -- The reduced expression `û v̂` of `w = uv`, with `u` a shuffle and `v ∈ Sₙ × Sₘ`.
  let F := cs.minimalCosetRepProdParabolicEquiv J
  let Ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)) :=
    fun w ↦ ω (F.symm w).1 ++ ω' (F.symm w).2
  have hΩprod (w) : cs.wordProd (Ω w) = w := by
    rw [cs.wordProd_append, hprod _ (F.symm w).1.property, hω'prod,
      ← cs.minimalCosetRepProdParabolicEquiv_apply]
    exact F.apply_symm_apply w
  have hΩred (w) : cs.IsReduced (Ω w) := by
    apply (hω _ (F.symm w).1.property).append_of_length_mul (hω'red _)
    rw [hprod _ (F.symm w).1.property, hω'prod]
    exact cs.length_mul_of_isMinimalCosetRep (F.symm w).1.property (F.symm w).2.property
  refine eq_top_iff.mpr ?_
  rw [← span_psi_mul_monomial_mul_e_eq_top (P := P) Ω hΩred hΩprod]
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨w, a, i⟩, rfl⟩
  -- The factor `ψ_v̂ y^a e(i)` lies in the image of concatenation.
  have hmem : ((ω' (F.symm w).2).map psi).prod * orderedProdEval y (monomial a (1 : k)) *
      e i ∈ (concat P n m).range :=
    mul_mem (mul_mem (Subalgebra.list_prod_mem _ fun _ h ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        exact psi_mem_range_concat (hω'J _ r hr))
      ((concat P n m).range.orderedProdEval_mem (fun r ↦ y_mem_range_concat r) _))
      (e_mem_range_concat i)
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp hmem
  refine ⟨_, (F.symm w).1.property, x, ?_⟩
  simp only [Ω, List.map_append, List.prod_append, hx, mul_assoc]

open scoped Classical in
/-- *$`R_{n+m}` is generated over $`R_n \otimes R_m` by the shuffle crossings.* For any choice of
reduced expressions $`\omega u` of the $`(n, m)`-shuffles $`u`, every element of $`R_{n+m}` is a sum
$`\sum_u \psi_{\omega u} \iota(x_u)` with $`x_u \in R_n \otimes R_m`. -/
theorem exists_sum_psi_mul_concat_eq (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃ x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) = z := by
  let L : ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) →ₗ[k] QuiverHeckeAlgebra P (n + m) :=
    ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      LinearMap.mulLeft k ((ω u).map psi).prod ∘ₗ (concat P n m).toLinearMap ∘ₗ LinearMap.proj u
  have hL : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← span_psi_mul_concat_eq_top ω hω hprod, Submodule.span_le]
    rintro _ ⟨u, hu, x, rfl⟩
    refine ⟨Pi.single ⟨u, hu⟩ x, ?_⟩
    simp [L, Pi.single_apply, apply_ite]
  obtain ⟨x, hx⟩ := hL ▸ Submodule.mem_top (x := z)
  exact ⟨x, by simpa [L] using hx⟩

end QuiverHeckeAlgebra

end TauCeti.KLR
