/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.CosetSpanning
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.Pi
import TauCeti.LinearAlgebra.Trace.Idempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur elements and the character expansion of the central Young idempotents

Let $`K` be a field and $`q` a unit of $`K` for which the quantum integers $`[d]_Q`, $`Q = q^2`,
$`0 < d \le n`, are nonzero. Then the seminormal representations identify the Hecke algebra
$`H_n(q)` with a product of full matrix algebras, one for each partition $`\mu` of $`n`
({name}`TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv`). Write $`\chi^{\mu}` for the character of the
block of $`\mu`, the trace of the seminormal representation of shape $`\mu`
({forward}`TauCeti.TypeAHeckeAlgebra.seminormalCharacter`), and $`z_{\mu}` for the central
idempotent of that block ({name}`TauCeti.TypeAHeckeAlgebra.seminormalCentralIdempotent`).

The canonical trace $`\tau`, the coefficient of $`T_1`
({name}`TauCeti.TypeAHeckeAlgebra.canonicalTrace`), is a trace form, so it is a linear combination
of the block characters. Its coefficients are the inverses of the *Schur elements* $`c_{\mu}`
({forward}`TauCeti.TypeAHeckeAlgebra.schurElement`):

$`\tau = \sum_{\mu} c_{\mu}^{-1} \chi^{\mu}`,

and $`c_{\mu}^{-1} = \tau(e_t)` for every seminormal path idempotent $`e_t` of shape $`\mu`. The
Schur elements are nonzero, because $`\tau` is nondegenerate. Since $`T_w` and $`T_{w^{-1}}` are
dual bases for $`\tau`, this gives the PBW coefficients of the central idempotents,

$`z_{\mu} = c_{\mu}^{-1} \sum_w \chi^{\mu}(T_{w^{-1}}) T_w`,

and the orthogonality relations
$`\sum_w \chi^{\mu}(T_w) \chi^{\nu}(T_{w^{-1}}) = \delta_{\mu\nu} c_{\mu} f^{\mu}`, where $`f^{\mu}`
is the number of standard tableaux of shape $`\mu`.

At a group-algebra parameter $`q = q^{-1}`, comparing the canonical trace with the trace of the
regular representation gives $`c_{\mu} = n! / f^{\mu}`. So
$`z_{\mu} = (f^{\mu} / n!) \sum_w \chi^{\mu}(w^{-1}) w`, the classical formula for the central
idempotents of the group algebra of the symmetric group.

## Main definitions

* {forward}`TauCeti.TypeAHeckeAlgebra.seminormalCharacter`: the character $`\chi^{\mu}` of the
  seminormal block of shape $`\mu`.
* {forward}`TauCeti.TypeAHeckeAlgebra.schurElement`: the Schur element $`c_{\mu}`.

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter`:
  $`\tau = \sum_{\mu} c_{\mu}^{-1} \chi^{\mu}`.
* {forward}`TauCeti.TypeAHeckeAlgebra.schurElement_ne_zero`: the Schur elements are nonzero.
* {forward}`TauCeti.TypeAHeckeAlgebra.basisTw_repr_seminormalCentralIdempotent`: the coefficient of
  $`T_w` in $`z_{\mu}` is $`c_{\mu}^{-1} \chi^{\mu}(T_{w^{-1}})`.
* {forward}`TauCeti.TypeAHeckeAlgebra.sum_seminormalCharacter_Tw_mul_seminormalCharacter_Tw_inv`:
  the orthogonality relations of the characters.
* {forward}`TauCeti.TypeAHeckeAlgebra.schurElement_of_eq_inv`: $`c_{\mu} = n! / f^{\mu}` when
  $`q = q^{-1}`.

## References

* M. Geck and G. Pfeiffer, _Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras_,
  OUP (2000), Sections 7.2 and 8.1, for Schur elements of symmetric algebras and the
  canonical trace of Iwahori–Hecke algebras.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-! ### The seminormal characters -/

/-- The character $`\chi^{\mu}` of the seminormal block of shape {lean}`μ`: the trace of the matrix
of $`x` in the seminormal representation of shape {lean}`μ`. -/
noncomputable def seminormalCharacter (μ : n.Partition) : TypeAHeckeAlgebra K q n →ₗ[K] K :=
  Matrix.traceLinearMap _ K K ∘ₗ LinearMap.proj μ ∘ₗ (seminormalPiEquiv hn).toLinearMap

/-- The seminormal character is the trace of the seminormal block. -/
theorem seminormalCharacter_apply (μ : n.Partition) (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ x = (seminormalPiEquiv hn x μ).trace :=
  (rfl)

/-- The seminormal characters are trace forms. -/
theorem seminormalCharacter_mul_comm (μ : n.Partition) (x y : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (x * y) = seminormalCharacter hn μ (y * x) := by
  rw [seminormalCharacter_apply, seminormalCharacter_apply, map_mul, map_mul, Pi.mul_apply,
    Pi.mul_apply, Matrix.trace_mul_comm]

/-- The degree of the seminormal character of shape {lean}`μ` is the number $`f^{\mu}` of standard
tableaux of shape {lean}`μ`. -/
@[simp]
theorem seminormalCharacter_one (μ : n.Partition) :
    seminormalCharacter hn μ 1 = standardCount (YoungDiagram.ofPartition μ) := by
  rw [seminormalCharacter_apply, map_one, Pi.one_apply, trace_one, standardCount_def]

open Classical in
/-- Multiplying by a central shape idempotent keeps the character of that shape and kills the
characters of all other shapes. -/
@[simp]
theorem seminormalCharacter_mul_seminormalCentralIdempotent (μ ν : n.Partition)
    (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (x * seminormalCentralIdempotent hn ν) =
      if μ = ν then seminormalCharacter hn μ x else 0 := by
  rw [seminormalCharacter_apply, map_mul, seminormalPiEquiv_seminormalCentralIdempotent,
    Pi.mul_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, mul_one, seminormalCharacter_apply]
  · rw [Pi.single_eq_of_ne h, mul_zero, trace_zero]

open Classical in
/-- The value of a seminormal character on a central shape idempotent. -/
@[simp]
theorem seminormalCharacter_seminormalCentralIdempotent (μ ν : n.Partition) :
    seminormalCharacter hn μ (seminormalCentralIdempotent hn ν) =
      if μ = ν then (standardCount (YoungDiagram.ofPartition μ) : K) else 0 := by
  simpa using seminormalCharacter_mul_seminormalCentralIdempotent hn μ ν 1

open Classical in
/-- Multiplying by a path idempotent kills the characters of all other shapes. -/
theorem seminormalCharacter_seminormalPathIdempotent_mul {μ : n.Partition}
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)} (h : μ ≠ t.1)
    (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (seminormalPathIdempotent hn t * x) = 0 := by
  rw [seminormalCharacter_apply, map_mul, seminormalPiEquiv_seminormalPathIdempotent_eq_single,
    Pi.mul_apply, Pi.single_eq_of_ne h, zero_mul, trace_zero]

/-! ### Schur elements -/

/-- The *Schur element* $`c_{\mu}` of the shape {lean}`μ`: the inverse of the canonical trace of a
seminormal path idempotent of shape {lean}`μ`. It does not depend on the tableau
({forward}`TauCeti.TypeAHeckeAlgebra.canonicalTrace_seminormalPathIdempotent`), and the canonical
trace is $`\sum_{\mu} c_{\mu}^{-1} \chi^{\mu}`. -/
noncomputable def schurElement (μ : n.Partition) : K :=
  (canonicalTrace (permCoxeterSystem n)
    (seminormalPathIdempotent hn ⟨μ, StandardYoungTableau.rowSuperstandard _⟩))⁻¹

/-- The canonical trace is a combination of the seminormal characters whose coefficient at a
shape is the trace of every path idempotent of that shape. -/
private theorem exists_canonicalTrace_eq_sum :
    ∃ c : n.Partition → K,
      (∀ t, canonicalTrace (permCoxeterSystem n) (seminormalPathIdempotent hn t) = c t.1) ∧
      ∀ x : TypeAHeckeAlgebra K q n,
        canonicalTrace (permCoxeterSystem n) x = ∑ μ, c μ * seminormalCharacter hn μ x := by
  classical
  obtain ⟨c, hc, hsum⟩ := LinearMap.exists_apply_eq_sum_mul_trace_of_map_mul_comm
    (canonicalTrace (permCoxeterSystem n) ∘ₗ (seminormalPiEquiv hn).symm.toLinearMap)
    fun x y => by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
        canonicalTrace_mul_comm]
  refine ⟨c, fun t => ?_, fun x => ?_⟩
  · rw [← hc t.1 t.2, ← seminormalPiEquiv_seminormalPathIdempotent_eq_single hn t]
    simp
  · simpa [seminormalCharacter_apply] using hsum (seminormalPiEquiv hn x)

/-- The canonical trace of a seminormal path idempotent is the inverse of the Schur element of
its shape. -/
@[simp]
theorem canonicalTrace_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    canonicalTrace (permCoxeterSystem n) (seminormalPathIdempotent hn t) =
      (schurElement hn t.1)⁻¹ := by
  obtain ⟨c, hc, -⟩ := exists_canonicalTrace_eq_sum hn
  rw [schurElement, inv_inv, hc, hc]

/-- *The canonical trace in terms of the seminormal characters*:
$`\tau = \sum_{\mu} c_{\mu}^{-1} \chi^{\mu}`. -/
theorem canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter
    (x : TypeAHeckeAlgebra K q n) :
    canonicalTrace (permCoxeterSystem n) x =
      ∑ μ, (schurElement hn μ)⁻¹ * seminormalCharacter hn μ x := by
  obtain ⟨c, hc, hsum⟩ := exists_canonicalTrace_eq_sum hn
  rw [hsum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [schurElement, inv_inv, hc]

/-- The canonical trace of an element times a central shape idempotent is a single character
term. -/
theorem canonicalTrace_mul_seminormalCentralIdempotent (μ : n.Partition)
    (x : TypeAHeckeAlgebra K q n) :
    canonicalTrace (permCoxeterSystem n) (x * seminormalCentralIdempotent hn μ) =
      (schurElement hn μ)⁻¹ * seminormalCharacter hn μ x := by
  classical
  rw [canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter hn]
  simp

/-- *The Schur elements are nonzero*, by the nondegeneracy of the canonical trace. -/
theorem schurElement_ne_zero (μ : n.Partition) : schurElement hn μ ≠ 0 := by
  classical
  intro h
  let t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) :=
    ⟨μ, StandardYoungTableau.rowSuperstandard _⟩
  apply seminormalPathIdempotent_ne_zero hn t
  rw [← forall_canonicalTrace_mul_eq_zero_iff (permCoxeterSystem n)]
  intro y
  rw [canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter hn]
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_cases hν : ν = μ
  · subst hν
    rw [h, _root_.inv_zero, zero_mul]
  · rw [seminormalCharacter_seminormalPathIdempotent_mul hn hν, mul_zero]

/-! ### The character expansion of the central idempotents -/

/-- *The PBW coefficients of a central shape idempotent*: the coefficient of $`T_w` in $`z_{\mu}` is
$`c_{\mu}^{-1} \chi^{\mu}(T_{w^{-1}})`. -/
theorem basisTw_repr_seminormalCentralIdempotent (μ : n.Partition)
    (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (seminormalCentralIdempotent hn μ) w =
      (schurElement hn μ)⁻¹ * seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) := by
  rw [← canonicalTrace_Tw_inv_mul, canonicalTrace_mul_seminormalCentralIdempotent]

/-- *The character expansion of a central shape idempotent*:
$`\sum_w \chi^{\mu}(T_{w^{-1}}) T_w = c_{\mu} z_{\mu}`. -/
theorem sum_seminormalCharacter_Tw_inv_smul_Tw (μ : n.Partition) :
    ∑ w, seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) •
        Tw q (permCoxeterSystem n) w =
      schurElement hn μ • seminormalCentralIdempotent hn μ := by
  conv_rhs => rw [← (basisTw q (permCoxeterSystem n)).sum_repr
    (seminormalCentralIdempotent hn μ)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [basisTw_repr_seminormalCentralIdempotent, coe_basisTw, smul_smul,
    mul_inv_cancel_left₀ (schurElement_ne_zero hn μ)]

open Classical in
/-- *The orthogonality relations* of the seminormal characters:
$`\sum_w \chi^{\mu}(T_w) \chi^{\nu}(T_{w^{-1}}) = \delta_{\mu\nu} c_{\mu} f^{\mu}`. -/
theorem sum_seminormalCharacter_Tw_mul_seminormalCharacter_Tw_inv (μ ν : n.Partition) :
    ∑ w, seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w) *
        seminormalCharacter hn ν (Tw q (permCoxeterSystem n) w⁻¹) =
      if μ = ν then schurElement hn μ * standardCount (YoungDiagram.ofPartition μ) else 0 := by
  have h := congrArg (seminormalCharacter hn μ) (sum_seminormalCharacter_Tw_inv_smul_Tw hn ν)
  simp only [map_sum, map_smul, smul_eq_mul, seminormalCharacter_seminormalCentralIdempotent]
    at h
  simp_rw [mul_comm (seminormalCharacter hn μ _)]
  rw [h]
  split_ifs with hμν
  · subst hμν
    rfl
  · exact mul_zero _

/-! ### Group-algebra parameters -/

/-- At a group-algebra parameter $`q = q^{-1}`, $`n!` times the canonical trace of a seminormal path
idempotent is the number of standard tableaux of its shape: both are the trace of right
multiplication by the idempotent on the regular representation. -/
theorem factorial_mul_canonicalTrace_seminormalPathIdempotent (hq : q = q⁻¹)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (n.factorial : K) * canonicalTrace (permCoxeterSystem n) (seminormalPathIdempotent hn t) =
      standardCount (YoungDiagram.ofPartition t.1) := by
  set e := seminormalPathIdempotent hn t
  let G := groupAlgebraEquiv (permCoxeterSystem n) hq
  have hidem : IsIdempotentElem (LinearMap.mulRight K e) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← LinearMap.mulRight_mul,
      ((completeOrthogonalIdempotents_seminormalPathIdempotent hn).idem t).eq]
  have hrange : LinearMap.range (LinearMap.mulRight K e) =
      (Ideal.span {e}).restrictScalars K := by
    ext x
    simp [Ideal.mem_span_singleton', eq_comm]
  have hreg : LinearMap.trace K _ (LinearMap.mulRight K e) =
      (n.factorial : K) * canonicalTrace (permCoxeterSystem n) e := by
    rw [← LinearMap.trace_conj' _ G.toLinearEquiv, AlgEquiv.linearEquivConj_mulRight,
      MonoidAlgebra.trace_mulRight, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin,
      canonicalTrace_apply, CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv _ hq]
  rw [← hreg, LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem, hrange,
    ← finrank_span_singleton_seminormalPathIdempotent hn t,
    (((Ideal.span {e}).restrictScalarsEquiv K).restrictScalars K).finrank_eq]

/-- At a group-algebra parameter $`q = q^{-1}` the criterion says that $`n!` is nonzero. -/
private theorem factorial_ne_zero_of_eq_inv
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (hq : q = q⁻¹) :
    (n.factorial : K) ≠ 0 := by
  refine factorial_ne_zero_of_additiveContent_ne_zero ?_ hn
  have h := congrArg (fun u : Kˣ => (u : K) * q) hq
  simpa [sq] using h

/-- *The Schur elements at a group-algebra parameter*: when $`q = q^{-1}`,
$`c_{\mu} = n! / f^{\mu}`. -/
theorem schurElement_of_eq_inv (hq : q = q⁻¹) (μ : n.Partition) :
    schurElement hn μ = n.factorial / standardCount (YoungDiagram.ofPartition μ) := by
  have h := factorial_mul_canonicalTrace_seminormalPathIdempotent hn hq
    ⟨μ, StandardYoungTableau.rowSuperstandard _⟩
  rw [canonicalTrace_seminormalPathIdempotent] at h
  rw [← h, div_mul_eq_div_div, div_self (factorial_ne_zero_of_eq_inv hn hq), one_div, inv_inv]

/-- *The central idempotents at a group-algebra parameter*: when $`q = q^{-1}`, the coefficient
of $`T_w` in $`z_{\mu}` is $`(f^{\mu} / n!) \chi^{\mu}(T_{w^{-1}})`. -/
theorem basisTw_repr_seminormalCentralIdempotent_of_eq_inv (hq : q = q⁻¹) (μ : n.Partition)
    (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (seminormalCentralIdempotent hn μ) w =
      standardCount (YoungDiagram.ofPartition μ) / n.factorial *
        seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) := by
  rw [basisTw_repr_seminormalCentralIdempotent, schurElement_of_eq_inv hn hq, inv_div]

end TauCeti.TypeAHeckeAlgebra
