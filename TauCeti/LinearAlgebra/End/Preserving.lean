/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.End.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms preserving a submodule over a base ring

For a scalar tower $`R \to S \to M` and an $`R`-submodule $`p`, the $`S`-linear endomorphisms of
$`M` mapping $`p` into itself form an $`R`-subalgebra {forward}`Submodule.endPreserving` applied to
$`S` and $`p`, a {name}`Subalgebra` over $`R` of {name}`Module.End` $`S` $`M`. Restricting scalars
to $`R` and applying {name}`AlgHom.restrictEnd` yields the canonical restriction homomorphism
{forward}`Submodule.endPreservingRestrictHom` applied to $`S` and $`p`, an $`R`-algebra homomorphism
from {forward}`Submodule.endPreserving` $`S` $`p` to {name}`Module.End` $`R` $`p`.

Pulling {forward}`Submodule.endPreserving` applied to $`S` and $`p` back along an $`R`-algebra
action $`\varphi`, an $`R`-algebra homomorphism from $`A` to {name}`Module.End` $`S` $`M` gives
the {name}`Subalgebra.comap` of {forward}`Submodule.endPreserving` $`S` $`p` along $`\varphi`, the
subalgebra of elements preserving $`p` (such as an integral Hecke algebra acting on modular forms),
with induced restriction homomorphism {forward}`AlgHom.restrictEndComap` applied to $`\varphi` and
$`p`, an $`R`-algebra homomorphism from that subalgebra to {name}`Module.End` $`R` $`p`.

## Main definitions and results

* {forward}`Submodule.endPreserving`, {forward}`Submodule.mem_endPreserving`,
  {forward}`Submodule.aeval_mem_endPreserving`, {forward}`Submodule.iInf_endPreserving_le`: the
  $`R`-subalgebra of $`S`-linear endomorphisms preserving $`p`, its stability under $`R`-polynomial
  evaluation, and its infimum monotonicity.
* {forward}`Submodule.endPreservingRestrictHom`,
  {forward}`Submodule.coe_endPreservingRestrictHom_apply`: restriction from
  {forward}`Submodule.endPreserving` $`S` $`p` to {name}`Module.End` $`R` $`p`.
* {forward}`AlgHom.restrictEndComap`, {forward}`AlgHom.coe_restrictEndComap_apply`: restriction of
  $`\varphi`, an $`R`-algebra homomorphism from $`A` to {name}`Module.End` $`S` $`M` on the
  {name}`Subalgebra.comap` of {forward}`Submodule.endPreserving` $`S` $`p` along $`\varphi` to
  {name}`Module.End` $`R` $`p`.
* {forward}`Subalgebra.restrictEndPreserving`, {forward}`Subalgebra.mem_restrictEndPreserving`:
  $`R`-subalgebra of $`\Lambda`-preserving $`S`-linear endomorphisms of a submodule $`M` that agree
  on $`M` with some element of an $`R`-subalgebra $`A` of {name}`Module.End` $`S` $`V`.

## Attribution

Adapted and generalized from the source's New.Patching.endPreserving in
[src/Lib/GaloisRep/Main/AllRanks.lean][AllRanks] and the source's
New.Patching.BaseLevel.integralEnd, the source's New.Patching.BaseLevel.heckeAlgebra, the source's
New.Patching.BaseLevel.heckeAction, and the source's New.Patching.BaseLevel.localOperators in
[src/Lib/GaloisRep/TaylorWiles.lean][TaylorWiles] of [grh-lean](https://github.com/lsernau/grh-lean)
(commits
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe)
and [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[AllRanks]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AllRanks.lean
[TaylorWiles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/TaylorWiles.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Submodule

variable {R M : Type*} [CommSemiring R] (S : Type*) [Semiring S] [AddCommMonoid M]
  [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M] [IsScalarTower R S M]

/-- The {lean}`R`-subalgebra of {lean}`S`-linear endomorphisms of {lean}`M` that preserve the
{lean}`R`-submodule {lean}`p`. -/
def endPreserving (p : Submodule R M) : Subalgebra R (Module.End S M) where
  carrier := {f : Module.End S M | ∀ x ∈ p, f x ∈ p}
  mul_mem' hf hg x hx := hf _ (hg x hx)
  one_mem' _ hx := hx
  add_mem' hf hg x hx := p.add_mem (hf x hx) (hg x hx)
  zero_mem' _ _ := p.zero_mem
  algebraMap_mem' r _ hx := p.smul_mem r hx

@[simp]
theorem mem_endPreserving {p : Submodule R M} {f : Module.End S M} :
    f ∈ p.endPreserving S ↔ ∀ x ∈ p, f x ∈ p :=
  Iff.rfl

/-- If an {lean}`S`-linear endomorphism {lean}`f` preserves an {lean}`R`-submodule {lean}`p`, then
so does any {lean}`R`-polynomial {lean}`Polynomial.aeval f P` in {lean}`f`. -/
theorem aeval_mem_endPreserving {p : Submodule R M} {f : Module.End S M}
    (hf : f ∈ p.endPreserving S) (P : Polynomial R) :
    Polynomial.aeval f P ∈ p.endPreserving S := by
  simpa [Polynomial.aeval_subalgebra_coe] using
    (Polynomial.aeval (⟨f, hf⟩ : p.endPreserving S) P).property

/-- Any endomorphism preserving every submodule in an indexed family preserves their infimum. -/
theorem iInf_endPreserving_le {ι : Type*} (p : ι → Submodule R M) :
    (⨅ i, (p i).endPreserving S) ≤ (⨅ i, p i).endPreserving S :=
  fun _ hf x hx ↦ (mem_iInf _).mpr fun i ↦
    iInf_le (fun j ↦ (p j).endPreserving S) i hf x ((mem_iInf _).mp hx i)

/-- Restriction of each {lean}`p`-preserving {lean}`S`-linear endomorphism to an {lean}`R`-linear
endomorphism of {lean}`p`. -/
def endPreservingRestrictHom (p : Submodule R M) : p.endPreserving S →ₐ[R] Module.End R p :=
  AlgHom.restrictEnd
    { (Module.End.restrictScalarsRingHom R S M).comp (p.endPreserving S).val.toRingHom with
      commutes' := fun _ ↦ by ext; simp }
    p fun f _ hx ↦ by simpa using f.prop _ hx

@[simp]
theorem coe_endPreservingRestrictHom_apply (p : Submodule R M) (f : p.endPreserving S) (x : p) :
    (endPreservingRestrictHom S p f x : M) = f.val x := by
  simp [endPreservingRestrictHom]

end Submodule

namespace AlgHom

section Comap

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M]

/-- Restriction of {lean}`φ : A →ₐ[R] Module.End S M` on {lean}`(p.endPreserving S).comap φ` to
{lean}`p`. -/
def restrictEndComap (φ : A →ₐ[R] Module.End S M) (p : Submodule R M) :
    (p.endPreserving S).comap φ →ₐ[R] Module.End R p :=
  (Submodule.endPreservingRestrictHom S p).comp
    ((φ.comp ((p.endPreserving S).comap φ).val).codRestrict (p.endPreserving S) fun a ↦
      by simpa only [AlgHom.comp_apply, Subalgebra.val_apply, ← Subalgebra.mem_comap] using a.prop)

@[simp]
theorem coe_restrictEndComap_apply (φ : A →ₐ[R] Module.End S M) (p : Submodule R M)
    (a : (p.endPreserving S).comap φ) (x : p) :
    (φ.restrictEndComap p a x : M) = φ a.val x := by
  simp [restrictEndComap]

end Comap

end AlgHom

namespace Subalgebra

section RestrictEndPreserving

variable {R S V : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid V]
  [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V] [IsScalarTower R S V]

/-- The {lean}`R`-subalgebra of {lean}`Λ`-preserving {lean}`S`-linear endomorphisms of {lean}`M`
that agree on {lean}`M` with some operator in {lean}`A`. -/
def restrictEndPreserving (A : Subalgebra R (Module.End S V)) (M : Submodule S V)
    (Λ : Submodule R V) :
    Subalgebra R ((Λ.comap (M.subtype.restrictScalars R)).endPreserving S) where
  carrier := {a | ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y}
  mul_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ * b₂, A.mul_mem hb₁ hb₂, fun y ↦ by simp [h₁, h₂]⟩
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ + b₂, A.add_mem hb₁ hb₂, fun y ↦ by simp [LinearMap.add_apply, h₁, h₂]⟩
  algebraMap_mem' r :=
    ⟨algebraMap R (Module.End S V) r, A.algebraMap_mem r, fun y ↦ by
      simp [Module.algebraMap_end_apply]⟩

@[simp]
theorem mem_restrictEndPreserving {A : Subalgebra R (Module.End S V)} {M : Submodule S V}
    {Λ : Submodule R V}
    {a : (Λ.comap (M.subtype.restrictScalars R)).endPreserving S} :
    a ∈ A.restrictEndPreserving M Λ ↔ ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y :=
  Iff.rfl

end RestrictEndPreserving

end Subalgebra
