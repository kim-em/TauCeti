/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Weights.Central
import scripts.DocRoles

set_option doc.verso true

/-!
# The space of morphisms between irreducible Lie modules

Let $`M` and $`N` be irreducible Lie modules over a Lie algebra $`L`. A nonzero morphism $`M \to N`
has kernel and range that are Lie submodules, so both are trivial or everything; being nonzero
forces the kernel to be $`\bot` and the range to be $`\top`, and the morphism is an equivalence
({forward}`TauCeti.LieModule.bijective_of_ne_zero`). So the morphism space is zero unless $`M` and
$`N` are equivalent.

Over an algebraically closed field the other case is just as rigid. Schur's lemma
({name}`TauCeti.exists_forall_apply_eq_smul`) makes every self-morphism of a finite-dimensional
irreducible module a scalar, so the endomorphism space is the line spanned by the identity, and
transporting along an equivalence gives the same for $`M \to N`. Together:

the space of Lie module morphisms from $`M` to $`N` has $`K`-dimension $`1` if $`M` and $`N` are
equivalent as Lie modules over $`L` (a $`K`-linear Lie module equivalence), and $`0` otherwise.

That dichotomy is the input a _multiplicity_ count needs: in a decomposition of $`M` into
irreducibles, each summand contributes $`1` to $`\dim_K \operatorname{Hom}_L(S, M)` when it is
equivalent to $`S` and $`0` when it is not. Reading the multiplicity off the $`K`-dimension of the
space of Lie module morphisms from $`S` to $`M` needs one further ingredient, additivity of the
morphism space over a direct sum; that is
{name (scope := "TauCeti.Algebra.Lie.DirectSum")}`TauCeti.LieModule.lieModuleHomDirectSumEquiv` of
{module -checked}`TauCeti.Algebra.Lie.Submodule.DirectSum`, and this file goes no further than the
two-irreducible dimension count.

## Main results

* {forward}`TauCeti.LieModule.bijective_of_ne_zero`: *a nonzero morphism between irreducible Lie
  modules is bijective*, over an arbitrary commutative ring.
* {forward}`TauCeti.LieModule.eq_zero_of_isEmpty_lieModuleEquiv` and
  {forward}`TauCeti.LieModule.subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv`: inequivalent
  irreducible Lie modules admit only the zero morphism.
* {forward}`TauCeti.LieModule.nonempty_lieModuleEquiv_iff_exists_ne_zero`: two irreducible Lie
  modules are equivalent exactly when some morphism between them is nonzero.
* {forward}`TauCeti.LieModule.finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv`: inequivalent
  irreducible Lie modules have a zero-dimensional morphism space over any commutative ring.
* {forward}`TauCeti.LieModule.nonempty_linearEquiv_lieModuleHom_swap`: the morphisms $`M \to N` and
  $`N \to M` between irreducible Lie modules span isomorphic spaces.
* {forward}`TauCeti.LieModule.finite_lieModuleHom_of_isIrreducible`: the morphism space from an
  irreducible Lie module that is Noetherian over the base ring to any irreducible is finitely
  generated.
* {forward}`TauCeti.LieModule.finrank_lieModuleHom_self`: *the endomorphisms of a finite-dimensional
  irreducible Lie module over an algebraically closed field are the scalars*, so the
  endomorphism space is a line.
* {forward}`TauCeti.LieModule.finrank_lieModuleHom_eq_one_iff`,
  {forward}`TauCeti.LieModule.finrank_lieModuleHom_eq_zero_iff` and
  {forward}`TauCeti.LieModule.finrank_lieModuleHom_le_one`: the dimension of the morphism space is
  $`1` when the two irreducible modules are equivalent and $`0` when they are not, packaged as
  {forward}`TauCeti.LieModule.finrank_lieModuleHom`. The vanishing criterion
  {forward (full := TauCeti.LieModule.finrank_lieModuleHom_eq_zero_iff)}`finrank_lieModuleHom_eq_zero_iff`
  holds over any field.

## Implementation notes

Schur's lemma itself, {name}`TauCeti.exists_forall_apply_eq_smul`, stays in
{module}`TauCeti.Algebra.Lie.Weights.Central`, where it is proved and where the central weight of an
irreducible module consumes it. This file is its consequence for whole morphism _spaces_, which
needs the morphism-space linear structure and nothing about weights.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §6.1.
* The statements mirror the categorical
  {name (scope := "Mathlib.CategoryTheory.Preadditive.Schur")}`CategoryTheory.finrank_hom_simple_simple`
  of {module -checked}`Mathlib.CategoryTheory.Preadditive.Schur`, which is unavailable here: Mathlib
  has no category of Lie modules over a fixed Lie algebra.
-/

public section

namespace TauCeti.LieModule

open Module (finrank)

universe u v w w₁

/-! ### Over an arbitrary commutative ring -/

section CommRing

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M]
variable [AddCommGroup N] [Module R N] [LieRingModule L N]
variable [_root_.LieModule.IsIrreducible R L M] [_root_.LieModule.IsIrreducible R L N]

omit [_root_.LieModule.IsIrreducible R L N] in
/-- A nonzero Lie module morphism with irreducible source is injective over any commutative
ring. No irreducibility of the target or finite-dimensionality is required. -/
theorem injective_of_ne_zero {f : M →ₗ⁅R,L⁆ N} (hf : f ≠ 0) : Function.Injective f := by
  rw [← LieModuleHom.ker_eq_bot]
  refine (IsSimpleOrder.eq_bot_or_eq_top f.ker).resolve_right fun h ↦ hf ?_
  ext m
  simpa using LieModuleHom.mem_ker.1 (h ▸ LieSubmodule.mem_top m)

/-- *Schur's lemma for Lie modules, in its bijectivity form*: a nonzero morphism between irreducible
Lie modules is bijective. Its kernel is a Lie submodule of {lean}`M` other than $`\top` and its
range is a Lie submodule of {lean}`N` other than $`\bot`, and irreducibility leaves no other option.
-/
theorem bijective_of_ne_zero {f : M →ₗ⁅R,L⁆ N} (hf : f ≠ 0) : Function.Bijective f := by
  constructor
  · exact injective_of_ne_zero hf
  · rw [← LieModuleHom.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top f.range).resolve_left fun h ↦ hf ?_
    ext m
    have hmem : f m ∈ f.range := (LieModuleHom.mem_range f _).2 ⟨m, rfl⟩
    rw [h, LieSubmodule.mem_bot] at hmem
    simpa using hmem

/-- A nonzero morphism between irreducible Lie modules makes them equivalent. -/
theorem nonempty_lieModuleEquiv_of_ne_zero {f : M →ₗ⁅R,L⁆ N} (hf : f ≠ 0) :
    Nonempty (M ≃ₗ⁅R,L⁆ N) :=
  ⟨LieModuleEquiv.ofBijective f (bijective_of_ne_zero hf)⟩

/-- *Inequivalent irreducible Lie modules admit only the zero morphism.* -/
theorem eq_zero_of_isEmpty_lieModuleEquiv (h : IsEmpty (M ≃ₗ⁅R,L⁆ N)) (f : M →ₗ⁅R,L⁆ N) : f = 0 :=
  by_contra fun hf ↦ (nonempty_lieModuleEquiv_of_ne_zero hf).elim h.elim

/-- The morphism space between inequivalent irreducible Lie modules is trivial. -/
theorem subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv (h : IsEmpty (M ≃ₗ⁅R,L⁆ N)) :
    Subsingleton (M →ₗ⁅R,L⁆ N) :=
  ⟨fun f g ↦ by
    rw [eq_zero_of_isEmpty_lieModuleEquiv h f, eq_zero_of_isEmpty_lieModuleEquiv h g]⟩

/-- *Two irreducible Lie modules are equivalent exactly when they admit a nonzero morphism.* -/
theorem nonempty_lieModuleEquiv_iff_exists_ne_zero :
    Nonempty (M ≃ₗ⁅R,L⁆ N) ↔ ∃ f : M →ₗ⁅R,L⁆ N, f ≠ 0 := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(e : M →ₗ⁅R,L⁆ N), fun h ↦ ?_⟩, fun ⟨_, hf⟩ ↦
    nonempty_lieModuleEquiv_of_ne_zero hf⟩
  have _i : Nontrivial M := _root_.LieModule.nontrivial_of_isIrreducible R L M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (e.injective (by simpa using congrArg (fun g : M →ₗ⁅R,L⁆ N ↦ g m) h))

variable [LieAlgebra R L] [_root_.LieModule R L N]

/-- Inequivalent irreducible Lie modules have a zero-dimensional morphism space over any
commutative ring. -/
theorem finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv (h : IsEmpty (M ≃ₗ⁅R,L⁆ N)) :
    finrank R (M →ₗ⁅R,L⁆ N) = 0 := by
  have := subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv h
  have := _root_.LieModule.nontrivial_of_isIrreducible R L M
  have := Module.nontrivial R M
  exact Module.finrank_zero_of_subsingleton

/-- The morphism space from an irreducible Lie module that is Noetherian over the base ring to
any irreducible Lie module is finitely generated. In particular, this applies to a finitely
generated source over a Noetherian commutative ring. -/
theorem finite_lieModuleHom_of_isIrreducible [IsNoetherian R M] :
    Module.Finite R (M →ₗ⁅R,L⁆ N) := by
  by_cases h : Nonempty (M ≃ₗ⁅R,L⁆ N)
  · have : IsNoetherian R N := isNoetherian_of_linearEquiv h.some.toLinearEquiv
    exact Module.Finite.equiv (h.some.congrLeft (P := N)).symm
  · have : Subsingleton (M →ₗ⁅R,L⁆ N) :=
      subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv (not_nonempty_iff.mp h)
    exact Module.Finite.of_surjective (0 : R →ₗ[R] (M →ₗ⁅R,L⁆ N))
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- *The morphisms $`M \to N` and $`N \to M` between irreducible Lie modules span isomorphic
spaces*, over any commutative ring. -/
theorem nonempty_linearEquiv_lieModuleHom_swap [_root_.LieModule R L M] :
    Nonempty ((M →ₗ⁅R,L⁆ N) ≃ₗ[R] (N →ₗ⁅R,L⁆ M)) := by
  by_cases h : Nonempty (M ≃ₗ⁅R,L⁆ N)
  · exact ⟨(h.some.congrRight (M := M)).symm.trans (h.some.congrLeft (P := M))⟩
  · have hempty : IsEmpty (M ≃ₗ⁅R,L⁆ N) := not_nonempty_iff.mp h
    have := subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv hempty
    have := subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv
      ⟨fun e : N ≃ₗ⁅R,L⁆ M ↦ hempty.elim e.symm⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end CommRing

/-! ### Over an arbitrary field -/

section Field

variable {K : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M]
variable [AddCommGroup N] [Module K N] [LieRingModule L N] [_root_.LieModule K L N]
variable [FiniteDimensional K M]
variable [_root_.LieModule.IsIrreducible K L M] [_root_.LieModule.IsIrreducible K L N]

/-- *The morphism space from a finite-dimensional irreducible Lie module to any irreducible Lie
module vanishes exactly when they are inequivalent*, over any field: a nonzero morphism, which
exists exactly for equivalent modules, makes the finite-dimensional morphism space nonzero. -/
theorem finrank_lieModuleHom_eq_zero_iff :
    finrank K (M →ₗ⁅K,L⁆ N) = 0 ↔ IsEmpty (M ≃ₗ⁅K,L⁆ N) := by
  refine ⟨fun h ↦ ?_, finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv⟩
  rw [← not_nonempty_iff]
  intro hne
  obtain ⟨f, hf⟩ := nonempty_lieModuleEquiv_iff_exists_ne_zero.1 hne
  have := finite_lieModuleHom_of_isIrreducible (R := K) (L := L) (M := M) (N := N)
  have := Module.finrank_zero_iff.1 h
  exact hf (Subsingleton.elim _ _)

end Field

/-! ### Over an algebraically closed field -/

section IsAlgClosed

variable (K : Type u) (L : Type v) (M : Type w) {N : Type w₁}
variable [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [_root_.LieModule K L M]
variable [AddCommGroup N] [Module K N] [LieRingModule L N] [_root_.LieModule K L N]
variable [FiniteDimensional K M] [_root_.LieModule.IsIrreducible K L M]

/-- *The endomorphism space of a finite-dimensional irreducible Lie module is a line.* Over an
algebraically closed field Schur's lemma makes every endomorphism a scalar multiple of the
identity, and the identity is nonzero because an irreducible module is nontrivial. -/
theorem finrank_lieModuleHom_self : finrank K (M →ₗ⁅K,L⁆ M) = 1 := by
  have _i : Nontrivial M := _root_.LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hid : (LieModuleHom.id : M →ₗ⁅K,L⁆ M) ≠ 0 := fun h ↦
    hm₀ (by simpa using congrArg (fun g : M →ₗ⁅K,L⁆ M ↦ g m₀) h)
  rw [finrank_eq_one_iff_of_ne_zero' _ hid]
  intro f
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul K L M f
  exact ⟨c, by ext m; simpa using (hc m).symm⟩

variable {M}

/-- Equivalent finite-dimensional irreducible Lie modules have a one-dimensional morphism space:
postcomposing with the equivalence identifies it with the endomorphism space. -/
theorem finrank_lieModuleHom_eq_one_of_nonempty_lieModuleEquiv (h : Nonempty (M ≃ₗ⁅K,L⁆ N)) :
    finrank K (M →ₗ⁅K,L⁆ N) = 1 := by
  rw [← (h.some.congrRight (M := M)).finrank_eq]
  exact finrank_lieModuleHom_self K L M

variable [_root_.LieModule.IsIrreducible K L N]

/-- *The morphism space from a finite-dimensional irreducible Lie module to any irreducible Lie
module is one-dimensional exactly when they are equivalent.* -/
theorem finrank_lieModuleHom_eq_one_iff :
    finrank K (M →ₗ⁅K,L⁆ N) = 1 ↔ Nonempty (M ≃ₗ⁅K,L⁆ N) := by
  refine ⟨fun h ↦ ?_, finrank_lieModuleHom_eq_one_of_nonempty_lieModuleEquiv K L⟩
  rw [← not_isEmpty_iff]
  intro hempty
  rw [finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv hempty] at h
  exact zero_ne_one h

/-- *The morphism space from a finite-dimensional irreducible Lie module to any irreducible Lie
module is at most a line.* -/
theorem finrank_lieModuleHom_le_one : finrank K (M →ₗ⁅K,L⁆ N) ≤ 1 := by
  rcases isEmpty_or_nonempty (M ≃ₗ⁅K,L⁆ N) with h | h
  · exact le_of_eq_of_le (finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv h) zero_le_one
  · exact le_of_eq (finrank_lieModuleHom_eq_one_of_nonempty_lieModuleEquiv K L h)

open scoped Classical in
/-- *Schur's lemma for finite-dimensional irreducible Lie modules over an algebraically closed
field, in its dimension form*: the morphism space is a line for equivalent modules and zero for
inequivalent ones. This is the per-summand contribution that a multiplicity count of $`S` in
{lean}`M` reads off the $`K`-dimension of the space of Lie module morphisms from $`S` to $`M`, which
additivity of the morphism space over a decomposition of {lean}`M` supplies:
{name (scope := "TauCeti.Algebra.Lie.Submodule.DirectSum")}`TauCeti.LieModule.finrank_lieModuleHom_eq_sum_of_isInternal`
of {module -checked}`TauCeti.Algebra.Lie.Submodule.DirectSum`. -/
theorem finrank_lieModuleHom :
    finrank K (M →ₗ⁅K,L⁆ N) = if Nonempty (M ≃ₗ⁅K,L⁆ N) then 1 else 0 := by
  split
  · exact finrank_lieModuleHom_eq_one_of_nonempty_lieModuleEquiv K L ‹_›
  · exact finrank_lieModuleHom_eq_zero_of_isEmpty_lieModuleEquiv (not_nonempty_iff.1 ‹_›)

end IsAlgClosed

end TauCeti.LieModule

namespace LieModule

variable {R : Type u} {L : Type v} {M : Type w} {S : Type w₁} [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [IsNoetherian R M]
variable [AddCommGroup S] [Module R S] [LieRingModule L S] [IsIrreducible R L S]

/-- *A Noetherian module has no morphism from an irreducible module that is not finitely generated.*
A morphism out of an irreducible {lean}`S` has kernel $`\bot` or $`\top`, so it is either zero or
injective, and an injective one would make {lean}`S` finitely generated. -/
theorem subsingleton_lieModuleHom_of_not_finite (hS : ¬ Module.Finite R S) :
    Subsingleton (S →ₗ⁅R,L⁆ M) := by
  have h0 : ∀ f : S →ₗ⁅R,L⁆ M, f = 0 := fun f ↦ by
    rcases eq_bot_or_eq_top f.ker with h | h
    · exact absurd (Module.Finite.of_injective f.toLinearMap
        ((LieModuleHom.ker_eq_bot f).mp h)) hS
    · exact LieModuleHom.ext fun x ↦ by
        have : x ∈ f.ker := h ▸ LieSubmodule.mem_top x
        simpa using this
  exact ⟨fun f g ↦ (h0 f).trans (h0 g).symm⟩

end LieModule
