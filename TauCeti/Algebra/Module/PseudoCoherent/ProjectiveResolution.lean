/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.Algebra.Module.PseudoCoherent.TwoOutOfThree

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudocoherence from resolutions by finitely generated projective modules

By definition, a module $`M` over a ring $`R` is $`m`-pseudocoherent
({name}`TauCeti.Huber.IsPseudoCoherentOver` applied to $`R`, $`M` and $`m`) when it has a resolution
$`\cdots \to F_1 \to F_0 \to M \to 0` by finite free modules that is exact at
$`M, F_0, \ldots, F_{m-1}`. This file shows that finite free modules can be replaced by arbitrary
finitely generated projective ones, and that the module in degree $`m` need not even be projective:
a resolution $`\cdots \to P_1 \to P_0 \to M \to 0`, exact at $`M, P_0, \ldots, P_{m-1}`, in which
$`P_0, \ldots, P_m` are finitely generated and $`P_0, \ldots, P_{m-1}` are projective, already makes
$`M` $`m`-pseudocoherent ({forward}`TauCeti.Huber.IsPseudoCoherentOver.of_exact`). In particular a
projective resolution of $`M` whose terms in degrees at most $`m` are finitely generated does
({forward}`CategoryTheory.ProjectiveResolution.isPseudoCoherentOver`).

This is how pseudocoherence is read off a resolution that arises naturally rather than from a
choice of finite free covers: for instance the cellular chains of the universal cover of a
$`K(G, 1)` CW complex form a projective resolution of the trivial module over the group ring, with
finitely generated terms in every degree in which the complex has finitely many cells.

The proof runs along the syzygies: the kernel $`K_i` of the differential out of $`P_i` is the
cokernel of the inclusion $`K_{i+1} \to P_{i+1}`, so
{name}`TauCeti.Huber.IsPseudoCoherentOver.cokernel` raises the degree of pseudocoherence by one at
each step down the resolution.

## Main results

* {forward}`TauCeti.Huber.IsPseudoCoherentOver.of_exact`: a partial resolution by finitely generated
  projective modules, exact at $`M, P_0, \ldots, P_{m-1}`, makes $`M` $`m`-pseudocoherent.
* {forward}`CategoryTheory.ProjectiveResolution.isPseudoCoherentOver`: a projective resolution whose
  terms in degrees at most $`m` are finitely generated makes $`M` $`m`-pseudocoherent.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section VIII.4, where modules of
  type $`\mathrm{FP}_n` are defined by partial resolutions by finitely generated projective modules.
-/

public section

namespace TauCeti.Huber.IsPseudoCoherentOver

open LinearMap

universe u v

section Exact

variable {R : Type u} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {P : ℕ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- The syzygies of a partial resolution $`\cdots \to P_1 \to P_0 \to M` with differentials
$`d i : P_{i+1} \to P_i` and augmentation {lean}`ε`: the kernel of {lean}`ε` in degree $`0`, and the
kernel of {lean}`d i` in degree $`i + 1`. -/
private def syzygy (d : ∀ i, P (i + 1) →ₗ[R] P i) (ε : P 0 →ₗ[R] M) : ∀ i, Submodule R (P i)
  | 0 => ker ε
  | i + 1 => ker (d i)

private theorem syzygy_zero (d : ∀ i, P (i + 1) →ₗ[R] P i) (ε : P 0 →ₗ[R] M) :
    syzygy d ε 0 = ker ε :=
  rfl

private theorem syzygy_succ (d : ∀ i, P (i + 1) →ₗ[R] P i) (ε : P 0 →ₗ[R] M) (i : ℕ) :
    syzygy d ε (i + 1) = ker (d i) :=
  rfl

/-- Along a partial resolution that is exact at $`P_0, \ldots, P_{N-1}`, with $`P_0, \ldots, P_N`
finitely generated and $`P_0, \ldots, P_{N-1}` projective, the syzygy in degree {lean}`i` is
{lean}`n`-pseudocoherent whenever $`i + n < N`. -/
private theorem syzygy_aux {d : ∀ i, P (i + 1) →ₗ[R] P i} {ε : P 0 →ₗ[R] M} {N : ℕ}
    (hex : ∀ j < N, range (d j) = syzygy d ε j) (hfin : ∀ j ≤ N, Module.Finite R (P j))
    (hproj : ∀ j < N, Module.Projective R (P j)) (n : ℕ) :
    ∀ i, i + n < N → IsPseudoCoherentOver R (syzygy d ε i) n := by
  induction n with
  | zero =>
    intro i hi
    have := hfin (i + 1) (by omega)
    rw [Nat.cast_zero, zero_iff, ← hex i (by omega)]
    exact Module.Finite.range _
  | succ n ih =>
    intro i hi
    have hrange := hex i (by omega)
    have := hfin (i + 1) (by omega)
    have := hproj (i + 1) (by omega)
    -- The syzygy in degree `i` is the cokernel of the inclusion of the syzygy in degree `i + 1`
    -- into `Pᵢ₊₁`, through the corestriction of `d i`.
    let g : P (i + 1) →ₗ[R] syzygy d ε i := (d i).codRestrict _ fun x ↦ hrange ▸ mem_range_self _ x
    have hg : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hrange ▸ hy : y ∈ range (d i))
      exact ⟨x, rfl⟩
    have hfg : Function.Exact (syzygy d ε (i + 1)).subtype g := by
      rw [exact_iff, ker_codRestrict, Submodule.range_subtype, syzygy_succ]
    exact cokernel (Submodule.injective_subtype _) hfg hg
      (fun _ ↦ by simpa using ih (i + 1) (by omega)) (of_projective.mono le_top)

/-- *Pseudocoherence from a resolution by finitely generated projective modules.* Let
$`\cdots \to P_1 \to P_0 \to M \to 0` be a sequence of modules, with differentials
$`d i : P_{i+1} \to P_i` and augmentation {lean}`ε`, that is exact at $`M, P_0, \ldots, P_{m-1}`. If
$`P_0, \ldots, P_m` are finitely generated and $`P_0, \ldots, P_{m-1}` are projective, then
{lean}`M` is {lean}`m`-pseudocoherent. For finite free $`P_i` the hypotheses are those of the
definition, {name}`TauCeti.Huber.isPseudoCoherentOver_iff` (Brown, _Cohomology of Groups_, VIII.4).
-/
theorem of_exact {m : ℕ∞} (d : ∀ i, P (i + 1) →ₗ[R] P i) (ε : P 0 →ₗ[R] M)
    (hfin : ∀ i : ℕ, (i : ℕ∞) ≤ m → Module.Finite R (P i))
    (hproj : ∀ i : ℕ, (i : ℕ∞) < m → Module.Projective R (P i)) (hε : Function.Surjective ε)
    (h₀ : 1 ≤ m → Function.Exact (d 0) ε)
    (hd : ∀ i : ℕ, ((i + 2 : ℕ) : ℕ∞) ≤ m → Function.Exact (d (i + 1)) (d i)) :
    IsPseudoCoherentOver R M m := by
  have hnat (N : ℕ) (hN : (N : ℕ∞) ≤ m) : IsPseudoCoherentOver R M N := by
    have := hfin 0 (by simp)
    cases N with
    | zero => exact zero_iff.mpr (.of_surjective ε hε)
    | succ n =>
      have hex : ∀ j < n + 1, range (d j) = syzygy d ε j := fun j hj ↦ by
        cases j with
        | zero =>
          rw [syzygy_zero]
          exact (exact_iff.mp (h₀ (le_trans (by simp) hN))).symm
        | succ j =>
          rw [syzygy_succ]
          exact (exact_iff.mp (hd j (le_trans (ENat.natCast_le_natCast.mpr (by omega)) hN))).symm
      have hK := syzygy_aux hex (fun j hj ↦ hfin j (le_trans (ENat.natCast_le_natCast.mpr hj) hN))
        (fun j hj ↦ hproj j (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hj) hN)) n 0 (by omega)
      rw [syzygy_zero] at hK
      have := hproj 0 (lt_of_lt_of_le (by simp) hN)
      exact cokernel (Submodule.injective_subtype _) (exact_subtype_ker_map ε) hε
        (fun _ ↦ by simpa using hK) (of_projective.mono le_top)
  induction m using ENat.recTopCoe with
  | top => exact top_iff.mpr fun n ↦ hnat n le_top
  | coe n => exact hnat n le_rfl

end Exact

end TauCeti.Huber.IsPseudoCoherentOver

namespace CategoryTheory.ProjectiveResolution

open TauCeti.Huber

universe u v

variable {R : Type u} [Ring R] [Small.{v} R] {M : ModuleCat.{v} R}

/-- *Pseudocoherence from a projective resolution.* If {lean}`M` has a projective resolution
{lean}`P` whose terms $`P_0, \ldots, P_m` are finitely generated, then {lean}`M` is
{lean}`m`-pseudocoherent; for $`m = \top` a projective resolution by finitely generated modules
makes {lean}`M` pseudocoherent. -/
theorem isPseudoCoherentOver (P : ProjectiveResolution M) {m : ℕ∞}
    (hfin : ∀ i : ℕ, (i : ℕ∞) ≤ m → Module.Finite R (P.complex.X i)) :
    IsPseudoCoherentOver R M m := by
  refine IsPseudoCoherentOver.of_exact (fun i ↦ (P.complex.d (i + 1) i).hom) (P.π.f 0).hom hfin
    (fun i _ ↦ inferInstance) ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    (fun _ ↦ ?_) (fun i _ ↦ ?_)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((ShortComplex.mk _ _ P.complex_d_comp_π_f_zero).exact_of_g_is_cokernel
        P.isColimitCokernelCofork)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i)

end CategoryTheory.ProjectiveResolution
