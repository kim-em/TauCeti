/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.CongruenceSpan
public import TauCeti.RingTheory.PowerSeries.Adic.Hom
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Power-Series Matrix Congruence Spans

Combines denominator-clearing power-series truncation
({name}`AlgHom.exists_pow_mul_eval_eq_add_pow_mul`) with matrix congruence spanning
({name}`AlgHom.sq_nsmul_mem_span_natCongruentSet`) for invertible matrices over $`S[\![X]\!]`
evaluated along an $`S`-algebra homomorphism $`\operatorname{ev}` from $`S[\![X]\!]` to $`B` with
$`\operatorname{algebraMap}_{S,B}(z) = q \cdot \operatorname{ev}(X)`.

## Main results

* {forward}`AlgHom.pow_nsmul_mem_span_natCongruentSet_of_eval`: for
  $`V \in \operatorname{Matrix}(d, d, S[\![X]\!])^\times` evaluated along an $`S`-algebra
  homomorphism $`\operatorname{ev}` from $`S[\![X]\!]` to $`B` with
  $`\operatorname{algebraMap}_{S,B}(z) = q \cdot \operatorname{ev}(X)`, if every $`D`-th tail
  $`z^D \cdot ev(G)` is congruent modulo $`I` to an element of $`S`, then $`q^{2 \cdot D} \cdot x`
  lies in {name}`Submodule.span` over $`S` of {name}`Matrix.natCongruentSet` applied to $`S`, the
  {name}`Matrix.map` of the {name}`Units.val` of $`V` along $`ev`, and $`I`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006), on Dwork-style
  Frobenius radius factorizations.
* Adapted from [New.Lift.Chart.pow\_smul\_mem\_span\_of\_unit][RadiusLemma-232] of grh-lean
  (https://github.com/lsernau/grh-lean, [src/Lib/PadicHodge/RadiusLemma.lean][RadiusLemma],
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary commutative rings,
  $`S`-algebras, ideals, and power-series evaluations.

[RadiusLemma-232]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/RadiusLemma.lean#L232
[RadiusLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/RadiusLemma.lean
-/

public section

open Matrix PowerSeries

namespace AlgHom

/-- Specialization of {name}`AlgHom.sq_nsmul_mem_span_natCongruentSet` to
{lean}`V : (Matrix d d S⟦X⟧)ˣ` evaluated along {lean}`ev : S⟦X⟧ →ₐ[S] B` with
{lean}`algebraMap S B z = (q : B) * ev X`: if every {lean}`D`-th tail $`z^D \cdot ev(G)` is
congruent modulo {lean}`I` to an element of {lean}`S`, then $`q^{2 \cdot D} \cdot x` lies in
{lean}`Submodule.span S (Matrix.natCongruentSet S (V.val.map ev) I)`. -/
theorem pow_nsmul_mem_span_natCongruentSet_of_eval {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (ev : S⟦X⟧ →ₐ[S] B) (I : Ideal B) {z : S} {q D : ℕ}
    (hX : algebraMap S B z = (q : B) * ev X) (V : (Matrix d d S⟦X⟧)ˣ)
    (htail : ∀ G : S⟦X⟧, ∃ a : S, algebraMap S B a - algebraMap S B z ^ D * ev G ∈ I)
    (x : d → S) :
    q ^ (2 * D) • x ∈ Submodule.span S (Matrix.natCongruentSet S (V.val.map ev) I) := by
  have happrox (G : S⟦X⟧) : ∃ s : S, algebraMap S B s - (q ^ D) • ev G ∈ I := by
    have hX' : algebraMap S B z = algebraMap S B (q : S) * ev X := by simpa using hX
    obtain ⟨s, G', hs⟩ := ev.exists_pow_mul_eval_eq_add_pow_mul hX' D G
    obtain ⟨a, ha⟩ := htail G'
    refine ⟨s + a, ?_⟩
    have hs' : (q : B) ^ D * ev G = algebraMap S B s + algebraMap S B z ^ D * ev G' := by
      simpa using hs
    have heq : algebraMap S B (s + a) - (q ^ D) • ev G =
        algebraMap S B a - algebraMap S B z ^ D * ev G' := by
      rw [map_add, nsmul_eq_mul, Nat.cast_pow]; linear_combination -hs'
    rwa [heq]
  rw [pow_mul']
  exact ev.sq_nsmul_mem_span_natCongruentSet I V
    (fun i j ↦ happrox _) (fun i j ↦ happrox _) x

end AlgHom
