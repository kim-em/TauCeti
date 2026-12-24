/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Logic.Function.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological entropy of the inverse of a bijection

A bijection $`e : X \simeq X` and its inverse have the same topological entropy on every invariant
set:
{lean}`fun {X : Type} [UniformSpace X] (e : X ≃ X) (F : Set X) => Dynamics.coverEntropy e.symm F = Dynamics.coverEntropy e F`
when $`e '' F = F`, in particular on {name}`Set.univ`, and the same holds for
{name}`Dynamics.coverEntropyInf`. No continuity is needed, so this applies to every homeomorphism of
a uniform space.

Two points are close for $`n + 1` steps of $`e^{-1}` exactly when their images under
{lean}`fun {X : Type} (e : X ≃ X) (n : ℕ) => e.symm^[n]` are close for $`n + 1` steps of $`e`
({forward}`Equiv.dynEntourage_symm`): both conditions say that $`e^j x` and $`e^j y` are close for
$`-n \le j \le 0`, read in the two time directions. Pushing dynamical covers forward by
{lean}`fun {X : Type} (e : X ≃ X) (n : ℕ) => e.symm^[n]` and back by $`e^n` matches the minimal
covers ({forward}`Equiv.coverMincard_symm`).

## Main results

* {forward}`Equiv.dynEntourage_symm`: the identity above.
* {forward}`Equiv.coverMincard_symm`: minimal dynamical covers of $`e^{-1}` and of $`e`.
* {forward}`TauCeti.coverEntropy_symm`, {forward}`TauCeti.coverEntropyInf_symm`: equality of the
  entropies on a set $`F` with $`e '' F = F`; {forward}`Equiv.coverEntropy_symm_univ`,
  {forward}`Equiv.coverEntropyInf_symm_univ` on the whole space, and
  {forward}`Homeomorph.coverEntropy_symm_univ`, {forward}`Homeomorph.coverEntropyInf_symm_univ` for
  a homeomorphism.
-/

public section

open Dynamics Set
open scoped Uniformity

variable {X : Type*}

namespace Equiv

/-- Two points are close for $`n + 1` steps of {lean}`e.symm` exactly when their images under
{lean}`e.symm^[n]` are close for $`n + 1` steps of {lean}`e`. -/
theorem dynEntourage_symm (e : X ≃ X) (U : SetRel X X) (n : ℕ) :
    dynEntourage e.symm U (n + 1) =
      Prod.map (e.symm^[n]) (e.symm^[n]) ⁻¹' dynEntourage e U (n + 1) := by
  ext ⟨x, y⟩
  simp only [mem_preimage, Prod.map_apply, mem_dynEntourage, Nat.lt_succ_iff]
  constructor
  · intro h j hj
    rw [e.rightInverse_symm.iterate_iterate_of_le hj, e.rightInverse_symm.iterate_iterate_of_le hj]
    exact h _ (Nat.sub_le n j)
  · intro h k hk
    have := h (n - k) (Nat.sub_le n k)
    rwa [e.rightInverse_symm.iterate_iterate_of_le (Nat.sub_le n k),
      e.rightInverse_symm.iterate_iterate_of_le (Nat.sub_le n k), Nat.sub_sub_self hk] at this

/-- Minimal dynamical covers of {lean}`F` for {lean}`e.symm` correspond to minimal dynamical covers
of {lean}`e.symm^[n] '' F` for {lean}`e`, at time $`n + 1`. -/
theorem coverMincard_symm (e : X ≃ X) (F : Set X) (U : SetRel X X) (n : ℕ) :
    coverMincard e.symm F U (n + 1) = coverMincard e (e.symm^[n] '' F) U (n + 1) := by
  classical
  have hinv : ∀ x, e.symm^[n] (e^[n] x) = x := e.leftInverse_symm.iterate n
  refine le_antisymm (le_iInf₂ fun t ht ↦ ?_) (le_iInf₂ fun s hs ↦ ?_)
  · -- push a cover of `e.symm^[n] '' F` for `e` back by `e^[n]`
    refine ((?_ : IsDynCoverOf e.symm F U (n + 1) (t.image (e^[n]))).coverMincard_le_card).trans
      (by exact_mod_cast Finset.card_image_le)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := ht (mem_image_of_mem _ hy)
    refine ⟨e^[n] x, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [dynEntourage_symm, mem_preimage, Prod.map_apply, hinv]
    exact hxy
  · -- push a cover of `F` for `e.symm` forward by `e.symm^[n]`
    refine ((?_ : IsDynCoverOf e (e.symm^[n] '' F) U (n + 1)
      (s.image (e.symm^[n]))).coverMincard_le_card).trans (by exact_mod_cast Finset.card_image_le)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hs hy
    refine ⟨e.symm^[n] x, Finset.mem_image_of_mem _ hx, ?_⟩
    rwa [dynEntourage_symm] at hxy

end Equiv

namespace TauCeti

/-- On a set {lean}`F` with $`e '' F = F`, minimal dynamical covers of {lean}`e.symm` and of
{lean}`e` have the same cardinality. -/
theorem coverMincard_symm_of_image_eq {e : X ≃ X} {F : Set X} (hF : e '' F = F)
    (U : SetRel X X) (n : ℕ) : coverMincard e.symm F U n = coverMincard e F U n := by
  rcases n with _ | n
  · simp only [coverMincard, IsDynCoverOf, dynEntourage_zero]
  · have hF' : e.symm '' F = F := (e.eq_image_iff_symm_image_eq F F).1 hF.symm
    rw [e.coverMincard_symm, image_iterate_eq, Function.iterate_fixed (f := image e.symm) hF' n]

/-- On a set {lean}`F` with $`e '' F = F`, the cover entropy of {lean}`e.symm` at an entourage is
that of {lean}`e`. -/
theorem coverEntropyEntourage_symm {e : X ≃ X} {F : Set X} (hF : e '' F = F) (U : SetRel X X) :
    coverEntropyEntourage e.symm F U = coverEntropyEntourage e F U := by
  simp only [coverEntropyEntourage, coverMincard_symm_of_image_eq hF]

/-- On a set {lean}`F` with $`e '' F = F`, the $`\liminf` cover entropy of {lean}`e.symm` at an
entourage is that of {lean}`e`. -/
theorem coverEntropyInfEntourage_symm {e : X ≃ X} {F : Set X} (hF : e '' F = F)
    (U : SetRel X X) : coverEntropyInfEntourage e.symm F U = coverEntropyInfEntourage e F U := by
  simp only [coverEntropyInfEntourage, coverMincard_symm_of_image_eq hF]

variable [UniformSpace X]

/-- A bijection and its inverse have the same topological entropy on every set {lean}`F` with
$`e '' F = F`. -/
theorem coverEntropy_symm {e : X ≃ X} {F : Set X} (hF : e '' F = F) :
    coverEntropy e.symm F = coverEntropy e F := by
  simp only [coverEntropy, coverEntropyEntourage_symm hF]

/-- A bijection and its inverse have the same $`\liminf` topological entropy on every set {lean}`F`
with $`e '' F = F`. -/
theorem coverEntropyInf_symm {e : X ≃ X} {F : Set X} (hF : e '' F = F) :
    coverEntropyInf e.symm F = coverEntropyInf e F := by
  simp only [coverEntropyInf, coverEntropyInfEntourage_symm hF]

end TauCeti

namespace Equiv

variable [UniformSpace X]

/-- A bijection and its inverse have the same topological entropy. -/
@[simp]
theorem coverEntropy_symm_univ (e : X ≃ X) : coverEntropy e.symm univ = coverEntropy e univ :=
  TauCeti.coverEntropy_symm (by rw [image_univ, e.range_eq_univ])

/-- A bijection and its inverse have the same $`\liminf` topological entropy. -/
@[simp]
theorem coverEntropyInf_symm_univ (e : X ≃ X) :
    coverEntropyInf e.symm univ = coverEntropyInf e univ :=
  TauCeti.coverEntropyInf_symm (by rw [image_univ, e.range_eq_univ])

end Equiv

namespace Homeomorph

variable [UniformSpace X]

/-- A homeomorphism and its inverse have the same topological entropy. -/
@[simp]
theorem coverEntropy_symm_univ (h : X ≃ₜ X) : coverEntropy h.symm univ = coverEntropy h univ :=
  h.toEquiv.coverEntropy_symm_univ

/-- A homeomorphism and its inverse have the same $`\liminf` topological entropy. -/
@[simp]
theorem coverEntropyInf_symm_univ (h : X ≃ₜ X) :
    coverEntropyInf h.symm univ = coverEntropyInf h univ :=
  h.toEquiv.coverEntropyInf_symm_univ

end Homeomorph
