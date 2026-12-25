/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree filtration of a symmetric algebra and its grading

The degree filtration of the symmetric algebra {name}`SymmetricAlgebra` of an $`R`-module $`M` is
the word filtration
{name}`TauCeti.Algebra.wordFiltration` of the generator map: its $`k`-th step is spanned by the
products of at most $`k` generators. Since every such product is homogeneous of degree at most $`k`,
an element of the $`k`-th step has no homogeneous component of degree above $`k`
({forward}`TauCeti.SymmetricAlgebra.coe_decompose_eq_zero_of_mem_wordFiltration`), and conversely
({forward}`TauCeti.SymmetricAlgebra.mem_wordFiltration_iff_coe_decompose_eq_zero`). In particular a
nonzero homogeneous element of degree $`n` does not have degree below $`n`
({forward}`TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious`), which is
how leading terms are read off in degree inductions on the symmetric algebra. A linear map
$`f : M \to N` preserves degrees under {name}`SymmetricAlgebra.map` $`f : S(M) \to S(N)`, and a
linear equivalence does so in both directions
({forward}`TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`).

## Main results

* {forward}`TauCeti.SymmetricAlgebra.coe_decompose_eq_zero_of_mem_wordFiltration`: an element of
  degree at most $`k` has zero homogeneous component in every degree above $`k`.
* {forward}`TauCeti.SymmetricAlgebra.mem_wordFiltration_iff_coe_decompose_eq_zero`: an element has
  degree at most $`k` exactly when its homogeneous components above $`k` vanish.
* {forward}`TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious`: the
  homogeneous elements of degree $`n` meet the elements of degree below $`n` only in zero.
* {forward}`TauCeti.SymmetricAlgebra.coe_decompose_eq_of_sub_mem_wordFiltrationPrevious`: an element
  equal to a homogeneous $`p` of degree $`n` up to lower degree has degree-$`n` component $`p`.
* {forward}`TauCeti.SymmetricAlgebra.map_mem_wordFiltration`,
  {forward}`TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`: induced maps preserve degrees.
-/

public section

namespace TauCeti.SymmetricAlgebra

open TauCeti.Algebra

universe u v

variable {R : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- *An element of degree at most {lean}`k` has no homogeneous component above {lean}`k`*: if
{lean}`x` lies in the {lean}`k`-th step of the degree filtration of the symmetric algebra and
$`k < n`, then the degree-{lean}`n` homogeneous component of {lean}`x` is zero. -/
theorem coe_decompose_eq_zero_of_mem_wordFiltration {k n : ℕ} (hkn : k < n)
    {x : _root_.SymmetricAlgebra R M} (hx : x ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) k) :
    (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = 0 := by
  rw [wordFiltration_eq_iSup_pow] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i y hy =>
      exact DirectSum.decompose_of_mem_ne _ hy (i.property.trans_lt hkn).ne
  | zero => simp
  | add y z _ _ hy hz => simp [DirectSum.decompose_add, hy, hz]

/-- *An element has degree at most {lean}`k` exactly when it has no homogeneous component above
{lean}`k`*: {lean}`x` lies in the {lean}`k`-th step of the degree filtration of the symmetric
algebra if and only if its degree-$`n` homogeneous component is zero for every $`n > k`. -/
theorem mem_wordFiltration_iff_coe_decompose_eq_zero {k : ℕ} {x : _root_.SymmetricAlgebra R M} :
    x ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) k ↔
      ∀ n, k < n →
        (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = 0 := by
  classical
  refine ⟨fun hx _ hkn ↦ coe_decompose_eq_zero_of_mem_wordFiltration hkn hx, fun hx ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R M) x]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rcases le_or_gt n k with hnk | hkn
  · exact wordFiltration_mono _ hnk (range_pow_le_wordFiltration _ n (SetLike.coe_mem _))
  · rw [hx n hkn]
    exact zero_mem _

/-- *A homogeneous element of degree {lean}`n` has degree below {lean}`n` only if it is zero*: the
degree-{lean}`n` homogeneous submodule of the symmetric algebra is disjoint from the step of the
degree filtration preceding degree {lean}`n`. -/
theorem disjoint_homogeneousSubmodule_wordFiltrationPrevious (n : ℕ) :
    Disjoint (homogeneousSubmodule R M n)
      (wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R M) n) := by
  refine Submodule.disjoint_def.mpr fun x hxn hx ↦ ?_
  cases n with
  | zero => rwa [wordFiltrationPrevious_zero, Submodule.mem_bot] at hx
  | succ k =>
      rw [wordFiltrationPrevious_succ] at hx
      rw [← DirectSum.decompose_of_mem_same _ hxn]
      exact coe_decompose_eq_zero_of_mem_wordFiltration (Nat.lt_succ_self k) hx

section Map

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- A linear map $`f : M \to N` preserves degrees under $`S(M) \to S(N)`. -/
theorem map_mem_wordFiltration (f : M →ₗ[R] N) {n : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) n) :
    _root_.SymmetricAlgebra.map R f p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R N) n :=
  TauCeti.Algebra.map_mem_wordFiltration _ _ _ (fun m ↦ by
    rw [_root_.SymmetricAlgebra.map_apply_ι]; exact apply_mem_wordFiltration_one _ _) hp

/-- A linear equivalence $`e : M \simeq N` preserves degrees under $`S(M) \simeq S(N)`, in both
directions. -/
theorem map_mem_wordFiltration_iff (e : M ≃ₗ[R] N) {n : ℕ} {p : _root_.SymmetricAlgebra R M} :
    _root_.SymmetricAlgebra.map R e.toLinearMap p ∈
        wordFiltration (_root_.SymmetricAlgebra.ι R N) n ↔
      p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) n := by
  refine ⟨fun h ↦ ?_, map_mem_wordFiltration _⟩
  have := map_mem_wordFiltration e.symm.toLinearMap h
  simpa [← AlgHom.comp_apply, _root_.SymmetricAlgebra.map_comp_map] using this

end Map

section Ring

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- *The leading term of an element is read off from its degree-{lean}`n` component*: if {lean}`x`
agrees with the homogeneous element {lean}`p` of degree {lean}`n` up to degree below {lean}`n`, then
the degree-{lean}`n` homogeneous component of {lean}`x` is {lean}`p`. -/
theorem coe_decompose_eq_of_sub_mem_wordFiltrationPrevious {n : ℕ}
    {x p : _root_.SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M n)
    (hx : x - p ∈ wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R M) n) :
    (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = p := by
  cases n with
  | zero =>
      rw [wordFiltrationPrevious_zero, Submodule.mem_bot, sub_eq_zero] at hx
      rw [hx, DirectSum.decompose_of_mem_same _ hp]
  | succ k =>
      rw [wordFiltrationPrevious_succ] at hx
      have h := coe_decompose_eq_zero_of_mem_wordFiltration (Nat.lt_succ_self k) hx
      rwa [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_same _ hp, sub_eq_zero] at h

end Ring

end TauCeti.SymmetricAlgebra
