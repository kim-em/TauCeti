/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.RepresentationTheory.Semisimple.SemiprimeSpan
public import TauCeti.RepresentationTheory.Semisimple.TraceForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate self-duality as an isomorphism with the twisted contragredient

Let $`G` be a group with an automorphism $`c`, $`K` a field of characteristic zero, $`\chi`, a
monoid homomorphism from $`G` to $`K`, a character and $`R`, a monoid homomorphism from $`G` to
$`\operatorname{Matrix}(\iota, \iota, K)`, a matrix representation. The standard notion of conjugate
self-duality with twist $`t` asks that $`R` be continuous and semisimple and that
$`g \mapsto R(c g)` be isomorphic to the twisted contragredient
$`g \mapsto \chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})`, that is
$`R(c(g)) P = P \left(\chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})\right)` for some
$`P \in \operatorname{GL}_{\iota}(K)` and all $`g`. This file proves that this is equivalent to
{name}`TauCeti.ConjSelfDual.IsConjSelfDual` for $`c`, $`\chi`, $`t` and $`R`, the form of the
notion on traces: continuity, nondegeneracy of the trace form on the span of $`R(G)`, and
$`\operatorname{tr} R(c(g)) = \chi(g)^{t - 1} \operatorname{tr} R(g^{-1})`.

The span of the twisted contragredient is the transpose of the span of $`R`, on which the trace form
is again nondegenerate, so that span is semiprime; $`g \mapsto R(c g)` has the same span as $`R`, so
it is semisimple; and a semisimple representation with the traces of a representation with semiprime
span is conjugate to it
({name}`MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`).

## Main results

* {forward}`TauCeti.ConjSelfDual.IsConjSelfDual.isSemisimpleRepresentation`: over any field, a
  conjugate self-dual representation is semisimple.
* {forward}`TauCeti.ConjSelfDual.IsConjSelfDual.exists_mul_eq_mul`: in characteristic zero,
  $`R \circ c` is conjugate to the twisted contragredient of a conjugate self-dual $`R`.
* {forward}`TauCeti.ConjSelfDual.IsConjSelfDual.of_mul_eq_mul`: in characteristic zero, a continuous
  semisimple $`R` with $`R \circ c` conjugate to its twisted contragredient is conjugate self-dual.
* {forward}`TauCeti.ConjSelfDual.isConjSelfDual_iff`: the equivalence of the two forms of the notion
  in characteristic zero.

## References

* The folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: [New.Selmer.IsConjSelfDual][SelmerHypotheses-292], the
  form on traces.

[SelmerHypotheses-292]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean#L292
-/

public section

namespace TauCeti.ConjSelfDual

open Matrix

variable {G K ι : Type*} [Group G] [Field K] [TopologicalSpace G] [TopologicalSpace K]
  [Fintype ι] [DecidableEq ι] {c : G ≃* G} {χ : G →* K} {t : ℕ} {R : G →* Matrix ι ι K}

/-- Over any field, a conjugate self-dual representation is semisimple: the trace form is
nondegenerate on the span of its image. -/
theorem IsConjSelfDual.isSemisimpleRepresentation (h : IsConjSelfDual c χ t R) :
    Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R) :=
  isSemisimpleRepresentation_of_nondegenerate R
    ((traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate)

/-- Over a field of characteristic zero, if {lean}`R` is conjugate self-dual with twist {lean}`t`,
then $`g \mapsto R(c g)` is conjugate to the twisted contragredient
$`g \mapsto \chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})`: some $`P \in \operatorname{GL}_{\iota}(K)` has
$`R(c(g)) P = P \left(\chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})\right)` for all $`g`.
-/
theorem IsConjSelfDual.exists_mul_eq_mul [CharZero K] (h : IsConjSelfDual c χ t R) :
    ∃ P : GL ι K, ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) := by
  have hR := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate
  -- `g ↦ R(c g)` has the same span as `R`, so its trace pairing is nondegenerate too
  have hRc : ∀ M ∈ Submodule.span K (Set.range (R.comp c.toMonoidHom)),
      (∀ g, (M * R.comp c.toMonoidHom g).trace = 0) → M = 0 := by
    intro M hM hMtr
    rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, c.surjective.range_comp] at hM
    exact hR M hM fun g ↦ by simpa using hMtr (c.symm g)
  have : (Representation.ofGL (R.comp c.toMonoidHom).toHomUnits).IsSemisimpleRepresentation := by
    rw [Representation.ofGL_toHomUnits]
    exact isSemisimpleRepresentation_of_nondegenerate _ hRc
  -- the twisted contragredient, as a homomorphism; its span is semiprime
  let ρ : G →* Matrix ι ι K :=
    { toFun g := χ g ^ (t - 1) • (R g⁻¹)ᵀ
      map_one' := by simp
      map_mul' g h := by
        simp only [_root_.mul_inv_rev, map_mul, transpose_mul, mul_pow, smul_mul_smul_comm] }
  have hρ := forall_eq_zero_of_forall_trace_mul_eq_zero_smul_transpose χ (t - 1) R hR
  exact MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero
    (R.comp c.toMonoidHom).toHomUnits ρ
    (fun _ hx ↦ eq_zero_of_mem_span_of_forall_mul_mul_eq_zero (v := ρ) hρ hx) (AlgHom.id K _)
    fun g ↦ by simp [ρ, h.trace_conj g]

/-- Over a field of characteristic zero, a continuous semisimple representation {lean}`R` such that
$`g \mapsto R(c g)` is conjugate by some $`P \in \operatorname{GL}_{\iota}(K)` to the twisted
contragredient $`g \mapsto \chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})` is conjugate self-dual with twist
{lean}`t`. -/
theorem IsConjSelfDual.of_mul_eq_mul [CharZero K] (hcont : Continuous R)
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)]
    (P : GL ι K) (hP : ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ)) :
    IsConjSelfDual c χ t R where
  continuous := hcont
  nondegenerate := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mpr
    fun _ hM ↦ eq_zero_of_mem_span_of_forall_trace_mul_eq_zero R hM
  trace_conj g := by
    have hconj : R (c g) = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
      rw [← hP g, mul_assoc, Units.mul_inv, mul_one]
    rw [hconj, trace_units_conj]
    simp

/-- *Conjugate self-duality on traces is the standard notion.* Over a field of characteristic zero,
{lean}`R` is conjugate self-dual with twist {lean}`t` (continuous, with nondegenerate trace form on
the span of its image and
$`\operatorname{tr} R(c(g)) = \chi(g)^{t - 1} \operatorname{tr} R(g^{-1})`) exactly when it is
continuous, semisimple, and $`g \mapsto R(c g)` is conjugate to the twisted contragredient
$`g \mapsto \chi(g)^{t - 1} \cdot {}^{t}R(g^{-1})`. -/
theorem isConjSelfDual_iff [CharZero K] :
    IsConjSelfDual c χ t R ↔ Continuous R ∧
      Representation.IsSemisimpleRepresentation
        ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R) ∧
      ∃ P : GL ι K, ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) :=
  ⟨fun h ↦ ⟨h.continuous, h.isSemisimpleRepresentation, h.exists_mul_eq_mul⟩,
    fun ⟨hcont, _, P, hP⟩ ↦ IsConjSelfDual.of_mul_eq_mul hcont P hP⟩

end TauCeti.ConjSelfDual
