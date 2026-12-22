/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.Algebra.Homology.Ext.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjectivity of torsion pullbacks on Ext and TotalExt

For an $`R`-linear abelian category $`C` ({name}`Ring` $`R` and
{name (full := CategoryTheory.Linear)}`Linear` $`R` $`C`), a scalar $`r : R`, an object $`M : C`
killed by $`r` ($`r \cdot 𝟙 M = 0`), and an object $`N : C` with
{name (full := CategoryTheory.Mono)}`Mono` $`(r \cdot 𝟙 N)`, we prove that pullback along
{name (full := CategoryTheory.Limits.cokernel.π)}`cokernel.π`
$`(r \cdot 𝟙 N) : N \longrightarrow \operatorname{cokernel}(r \cdot 𝟙 N)` is surjective on
$`\operatorname{Ext}^n(-, M)` and {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`
$`(-, M)`, and that any morphism $`f : N \longrightarrow L` with a factorization
$`f \gg s = q \gg \operatorname{cokernel}.\pi(r \cdot 𝟙 A) \gg j` (for some
$`s : L \longrightarrow Q` with {name (full := CategoryTheory.Mono)}`Mono` $`(r \cdot 𝟙 A)` and
surjective pullbacks along $`q` and $`j`) induces surjective pullbacks on
$`\operatorname{Ext}^n(-, M)` and {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`
$`(-, M)`. The $`\mathbb{N}`-scalar ($`\ell \cdot 𝟙 \_`) versions follow by taking
$`R = \mathbb{Z}`:

* {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_cokernel_π_smul_surjective`,
  {forward}`CategoryTheory.Abelian.TotalExt.mk₀_comp_cokernel_π_smul_surjective`,
  {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`,
  {forward}`CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul` (and
  their $`\mathbb{N}`-scalar specializations
  {forward (full := CategoryTheory.Abelian.Ext.precomp_mk₀_cokernel_π_nsmul_surjective)}`Ext.precomp_mk₀_cokernel_π_nsmul_surjective`,
  {forward (full := CategoryTheory.Abelian.TotalExt.mk₀_comp_cokernel_π_nsmul_surjective)}`TotalExt.mk₀_comp_cokernel_π_nsmul_surjective`,
  {forward (full := CategoryTheory.Abelian.Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_nsmul)}`Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_nsmul`,
  {forward (full := CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_nsmul)}`TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_nsmul`):
  surjectivity of pullbacks on $`\operatorname{Ext}` and
  {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/Cohomology/TorsionTheories.lean][TorsionTheories] (the source's lemma that
  $`\ell`-multiples vanish on total cohomology, the source's lemma on surjectivity of pullback along
  the abelian cokernel projection, the source's lemma on surjectivity of pullback along the locally
  constant sheaf map), generalized from $`\mathcal{l}`-torsion functor coefficients on functors
  $`C \longrightarrow \operatorname{AddCommGrpCat}` to arbitrary $`R`-linear abelian categories.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TorsionTheories]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/TorsionTheories.lean
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section Linear

variable {R : Type*} [Ring R] [Linear R C]

/-- If $`r \cdot 𝟙 N` is a monomorphism and $`r \cdot 𝟙 M = 0`, then pullback along
{lean}`cokernel.π (r • 𝟙 N) : N ⟶ cokernel (r • 𝟙 N)` is surjective on
$`\operatorname{Ext}^n(-, M)`. -/
theorem Ext.precomp_mk₀_cokernel_π_smul_surjective {N M : C} {r : R} [Mono (r • 𝟙 N)]
    (hM : r • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (r • 𝟙 N))).precomp M (zero_add n)) := fun y ↦
  Ext.contravariant_sequence_exact₂ (TauCeti.cokernelSequence_shortExact (r • 𝟙 N)) M y <| by
    dsimp only [ShortComplex.cokernelSequence]
    rw [Ext.mk₀_smul_id_comp]
    exact Ext.smul_eq_zero_of_smul_id_eq_zero hM y

/-- If {lean}`f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j` where pullbacks along {lean}`q` and {lean}`j`
are surjective on $`\operatorname{Ext}^n(-, M)`, $`r \cdot 𝟙 A` is a monomorphism, and
$`r \cdot 𝟙 M = 0`, then pullback along {lean}`f` is surjective on $`\operatorname{Ext}^n(-, M)`. -/
theorem Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul {N L A Q M : C} {r : R}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (r • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j) [Mono (r • 𝟙 A)] {n : ℕ}
    (hq : Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : r • 𝟙 M = 0) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  have h := hq.comp ((Ext.precomp_mk₀_cokernel_π_smul_surjective hM n).comp hj)
  rw [← Ext.precomp_mk₀_comp, ← Ext.precomp_mk₀_comp, ← hfac, Ext.precomp_mk₀_comp] at h
  exact h.of_comp

end Linear

/-- If $`r \cdot 𝟙 N` is a monomorphism and $`r \cdot 𝟙 M = 0` in an {lean}`R`-linear abelian
category, then pullback along {lean}`cokernel.π (r • 𝟙 N)` is surjective on
{name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt` $`(-, M)`. -/
theorem TotalExt.mk₀_comp_cokernel_π_smul_surjective {R : Type*} [Ring R] [Linear R C]
    {N M : C} {r : R} [Mono (r • 𝟙 N)] (hM : r • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (r • 𝟙 N)))) :=
  (TotalExt.mk₀_comp_surjective_iff _).mpr (Ext.precomp_mk₀_cokernel_π_smul_surjective hM)

/-- {name}`TotalExt` counterpart of {name}`Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`.
-/
theorem TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul {R : Type*} [Ring R] [Linear R C]
    {N L A Q M : C} {r : R} {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (r • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j) [Mono (r • 𝟙 A)]
    (hq : ∀ n, Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : ∀ n, Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : r • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) :=
  (TotalExt.mk₀_comp_surjective_iff f).mpr fun n ↦
    Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul hfac (hq n) (hj n) hM

/-- If $`\mathcal{l} \cdot 𝟙 N` is a monomorphism and $`\mathcal{l} \cdot 𝟙 M = 0`, then pullback
along {lean}`cokernel.π (ℓ • 𝟙 N)` is surjective on $`\operatorname{Ext}^n(-, M)`. -/
theorem Ext.precomp_mk₀_cokernel_π_nsmul_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (ℓ • 𝟙 N))).precomp M (zero_add n)) := by
  rw [← natCast_zsmul (𝟙 N) ℓ] at *
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  exact Ext.precomp_mk₀_cokernel_π_smul_surjective hM n

/-- If $`\mathcal{l} \cdot 𝟙 N` is a monomorphism and $`\mathcal{l} \cdot 𝟙 M = 0`, then pullback
along {lean}`cokernel.π (ℓ • 𝟙 N)` is surjective on
{name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt` $`(-, M)`. -/
theorem TotalExt.mk₀_comp_cokernel_π_nsmul_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (ℓ • 𝟙 N)))) :=
  (TotalExt.mk₀_comp_surjective_iff _).mpr (Ext.precomp_mk₀_cokernel_π_nsmul_surjective hM)

/-- $`\mathbb{N}`-scalar specialization of
{name}`Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`. -/
theorem Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_nsmul {N L A Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (ℓ • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (ℓ • 𝟙 A) ≫ j) [Mono (ℓ • 𝟙 A)] {n : ℕ}
    (hq : Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  revert j hfac hj ‹Mono (ℓ • 𝟙 A)›
  rw [← natCast_zsmul (𝟙 A) ℓ]
  intro j hfac _ hj
  exact Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul hfac hq hj hM

/-- $`\mathbb{N}`-scalar specialization of
{name}`TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul`. -/
theorem TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_nsmul {N L A Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (ℓ • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (ℓ • 𝟙 A) ≫ j) [Mono (ℓ • 𝟙 A)]
    (hq : ∀ n, Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : ∀ n, Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) :=
  (TotalExt.mk₀_comp_surjective_iff f).mpr fun n ↦
    Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_nsmul hfac (hq n) (hj n) hM

end CategoryTheory.Abelian
