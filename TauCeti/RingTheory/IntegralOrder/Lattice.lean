/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.Ideal.Quotient.Index

set_option doc.verso true

/-!
# Extending a lattice to an overorder

Let $`\Lambda` and $`\Gamma` be orders in an algebra, and choose a denominator $`r` with
$`r \Gamma \subseteq \Lambda`. For a $`\Lambda`-submodule $`M` of a representation, its
$`\Gamma`-span $`N` satisfies $`r N \subseteq M \subseteq N`. When the base ring has finite
quotients, only finitely many $`M` can therefore give the same finitely generated $`N`. They
represent every $`\Lambda`-lattice whose enlarged span is isomorphic to $`N`, even in a different
representation. This is the reduction to an overorder in the Jordan–Zassenhaus theorem (I. Reiner,
_Maximal Orders_, §26).
-/

public section

open Submodule Pointwise

namespace Submodule

/-- If $`r \Gamma \subseteq \Lambda` and $`R / (r)` is finite, only finitely many
{lean}`Λ`-submodules have a prescribed {lean}`Γ`-span finitely generated over {lean}`R`. -/
theorem finite_setOf_span_eq_of_smul_mem {R A V : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [AddCommMonoid V] [Module A V] [Module R V] [IsScalarTower R A V]
    {Λ Γ : Subalgebra R A} (N : Submodule Γ V) (hN : (N.restrictScalars R).FG)
    {r : R} (h : ∀ a ∈ Γ, r • a ∈ Λ) [Finite (R ⧸ Ideal.span {r})] :
    {M : Submodule Λ V | span Γ (M : Set V) = N}.Finite := by
  have hfin := (N.restrictScalars R).finite_Icc_smul hN (Ideal.span {r})
  rw [ideal_span_singleton_smul] at hfin
  refine (hfin.preimage (restrictScalars_injective R Λ V).injOn).subset ?_
  intro M (hM : span Γ (M : Set V) = N)
  refine ⟨hM ▸ M.smul_restrictScalars_span_le h, ?_⟩
  exact fun x hx => hM ▸ subset_span hx

/-- *Finite fibers up to isomorphism in the reduction to an overorder.* Suppose {lean}`R` has finite
quotients by nonzero ideals. Let $`\Lambda \le \Gamma` be subalgebras with {lean}`Γ` finite over
{lean}`R` and contained in the fraction-field span of {lean}`Λ`. For each finitely generated
{lean}`Γ`-module {lean}`N` inside a representation, there is a finite family of {lean}`Λ`-submodules
spanning {lean}`N` which represents every {lean}`Λ`-submodule with {lean}`Γ`-span isomorphic to
{lean}`N`. The representatives work in every ambient representation. -/
theorem exists_finset_representatives_of_span {R K A V : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Semiring A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] [Ring.HasFiniteQuotients R]
    [AddCommMonoid V] [Module A V]
    {Λ Γ : Subalgebra R A} (N : Submodule Γ V) (hN : N.FG) (hle : Λ ≤ Γ)
    (hspan : (Γ : Set A) ⊆ span K (Λ : Set A)) [Module.Finite R Γ] :
    ∃ s : Finset (Submodule Λ V), (∀ P, P ∈ s ↔ span Γ (P : Set V) = N) ∧
      ∀ {W : Type*} [AddCommMonoid W] [Module A W] (M : Submodule Λ W),
        (span Γ (M : Set W) ≃ₗ[Γ] N) → ∃ P ∈ s, Nonempty (M ≃ₗ[Λ] P) := by
  classical
  have hΓ : (Subalgebra.toSubmodule Γ).FG := Module.Finite.iff_fg.1 ‹_›
  obtain ⟨r, hr, h⟩ := hΓ.exists_smul_mem_of_le_span (M := Subalgebra.toSubmodule Λ)
    (nonZeroDivisors R) hspan
  have := IsDomain.of_faithfulSMul R K
  have : Finite (R ⧸ Ideal.span {r}) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero hr))
  let := Module.compHom V (algebraMap R A)
  let := IsScalarTower.of_compHom R A V
  have hs := N.finite_setOf_span_eq_of_smul_mem (hN.restrictScalars (R := R)) h
  refine ⟨hs.toFinset, fun _ => hs.mem_toFinset, ?_⟩
  intro W _ _ M e
  -- The inclusion of subalgebras lets the span isomorphism restrict to Λ-scalars.
  let : SMul Λ Γ := ⟨fun a b => Subalgebra.inclusion hle a * b⟩
  let : IsScalarTower Λ Γ W := ⟨fun a b x => mul_smul (a : A) (b : A) x⟩
  let : IsScalarTower Λ Γ V := ⟨fun a b x => mul_smul (a : A) (b : A) x⟩
  obtain ⟨P, hP, eP⟩ := M.exists_span_eq_and_nonempty_linearEquiv e
  exact ⟨P, hs.mem_toFinset.2 hP, eP⟩

end Submodule
