/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Finiteness.Nakayama
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms that are surjective modulo an ideal

Let $`M` be a finitely generated module over a commutative ring $`R`, $`f` an endomorphism of $`M`
and $`I` an ideal of $`R`. If $`f` is surjective modulo $`I`, that is $`M = f(M) + I \cdot M`, then
no nonzero vector of the $`I`-torsion $`M[I] = \{x \mid I \cdot x = 0\}` is killed by $`f`
({forward}`Module.End.disjoint_ker_torsionBySet_of_codisjoint_range`). For a principal ideal $`(r)`
this says that $`M = f(M) + rM` forces $`\ker f \cap M[r] = 0`
({forward}`Module.End.disjoint_ker_torsionBy_of_codisjoint_range`). Over $`R = \mathbb{Z}` it
applies to every finitely generated abelian group, in particular to every finite one, and every
integer $`n`, including $`n = 0`.

The proof views $`M` as a module over $`R[X]` on which $`X` acts as $`f` ({name}`Module.AEval'`).
The hypothesis says $`M = J \cdot M` for the ideal $`J = (X) + I R[X]`, so Nakayama's lemma gives an
$`s \equiv 1` modulo $`J` that kills $`M`, while $`J` kills $`\ker f \cap M[I]`. For $`I = \bot` the
statement is Vasconcelos' theorem that a surjective endomorphism of a finitely generated module over
a commutative ring is injective, proved in this way in Matsumura's book; Mathlib has it as
{name (scope := "Mathlib.RingTheory.OrzechProperty")}`OrzechProperty.injective_of_surjective_endomorphism`.

Finite generation cannot be dropped: multiplication by $`3` on $`\mathbb{Q}/\mathbb{Z}` is
surjective but kills the nonzero $`3`-torsion.

## Main results

* {forward}`Module.End.disjoint_ker_torsionBySet_of_codisjoint_range`: if $`M = f(M) + I \cdot M`,
  then $`\ker f` and the $`I`-torsion meet in zero.
* {forward}`Module.End.disjoint_ker_torsionBy_of_codisjoint_range`: if $`M = f(M) + r \cdot M`, then
  $`\ker f` and the $`r`-torsion meet in zero.

## References

* H. Matsumura, _Commutative Ring Theory_, Cambridge University Press (1986), Theorem 2.4.
* W. V. Vasconcelos, _On finitely generated flat modules_, Trans. Amer. Math. Soc. 138 (1969),
  505–512.
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887 (v3), Lemma 3.5, a step of which is the case of a finite
  abelian group.
-/

public section

open Polynomial Submodule
open scoped Pointwise

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- *An endomorphism that is surjective modulo an ideal {lean}`I` is injective on the
{lean}`I`-torsion.* If {lean}`f` is an endomorphism of a finitely generated module {lean}`M` over a
commutative ring with $`M = f(M) + I \cdot M`, then the only vector of {lean}`M` killed by {lean}`f`
and by every element of {lean}`I` is zero. For $`I = \bot` this says that a surjective endomorphism
is injective. -/
theorem disjoint_ker_torsionBySet_of_codisjoint_range (f : Module.End R M) {I : Ideal R}
    (h : Codisjoint (LinearMap.range f) (I • ⊤)) :
    Disjoint (LinearMap.ker f) (torsionBySet R M I) := by
  -- View `M` as the `R[X]`-module `AEval' f`, on which `X` acts as `f`.
  set e := AEval'.of f
  set J : Ideal R[X] := Ideal.span {X} ⊔ I.map C
  -- The hypothesis says `M = J • M`.
  have hle : LinearMap.range f ⊔ I • ⊤ ≤
      ((J • ⊤ : Submodule R[X] (AEval' f)).restrictScalars R).comap e.toLinearMap := by
    refine sup_le ?_ (smul_le.2 fun r hr m _ ↦ ?_)
    · rintro _ ⟨m, rfl⟩
      rw [mem_comap, LinearEquiv.coe_toLinearMap, restrictScalars_mem, ← AEval'.X_smul_of]
      exact smul_mem_smul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self X)) mem_top
    · rw [mem_comap, LinearEquiv.coe_toLinearMap, restrictScalars_mem, map_smul, ← AEval.C_smul]
      exact smul_mem_smul (Ideal.mem_sup_right (Ideal.mem_map_of_mem C hr)) mem_top
  have hJ : (⊤ : Submodule R[X] (AEval' f)) ≤ J • ⊤ := fun m _ ↦ by
    have hm : e.symm m ∈ LinearMap.range f ⊔ I • ⊤ := by
      rw [codisjoint_iff.1 h]
      exact mem_top
    simpa only [mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      restrictScalars_mem] using hle hm
  -- Nakayama's lemma gives `s ≡ 1` modulo `J` that kills `M`.
  obtain ⟨s, hs1, hs⟩ :=
    exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J ⊤ Module.Finite.fg_top hJ
  refine disjoint_def.2 fun x hfx hIx ↦ e.map_eq_zero_iff.1 ?_
  -- `J` kills `e x`, since `X` acts as `f` and `I` kills `x`.
  have hJx : J ≤ LinearMap.ker (LinearMap.toSpanSingleton R[X] (AEval' f) (e x)) := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun r hr ↦ ?_)
    · rintro _ rfl
      simp [e, AEval'.X_smul_of, LinearMap.mem_ker.1 hfx]
    · simp [e, AEval.C_smul, ← map_smul, (mem_torsionBySet_iff _ x).1 hIx ⟨r, hr⟩]
  have h1 : (s - 1) • e x = 0 := by
    simpa only [LinearMap.toSpanSingleton_apply] using LinearMap.mem_ker.mp (hJx hs1)
  rwa [sub_smul, one_smul, hs _ mem_top, zero_sub, neg_eq_zero] at h1

/-- *An endomorphism that is surjective modulo {lean}`r` is injective on the {lean}`r`-torsion.* If
{lean}`f` is an endomorphism of a finitely generated module {lean}`M` over a commutative ring with
$`M = f(M) + r \cdot M`, then $`\ker f \cap M[r] = 0`. Over $`\mathbb{Z}` this applies to a finite
abelian group {lean}`M` and every integer {lean}`r`; for $`r = 0` it says that a surjective
endomorphism is injective. -/
theorem disjoint_ker_torsionBy_of_codisjoint_range (f : Module.End R M) {r : R}
    (h : Codisjoint (LinearMap.range f) (r • ⊤)) :
    Disjoint (LinearMap.ker f) (torsionBy R M r) := by
  rw [← torsionBySet_span_singleton_eq]
  exact f.disjoint_ker_torsionBySet_of_codisjoint_range (I := Ideal.span {r})
    (by rwa [ideal_span_singleton_smul])

end Module.End
