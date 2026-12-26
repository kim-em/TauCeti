/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.LinearAlgebra.End.Preserving
import scripts.DocRoles

set_option doc.verso true

/-!
# Closedness of submodule-preserving endomorphism subalgebras

For a scalar tower $`R \to S \to M`, an $`R`-submodule $`p`, a {name}`Submodule` of $`M` over $`R`,
and an $`R`-algebra action $`\varphi \colon A \to \operatorname{End}_S(M)`, an {name}`AlgHom` into
{name}`Module.End` from a topological algebra $`A`, when $`p` is cut out by closed conditions
$`ev i x \in C i` in topological spaces $`E(i)` with continuous orbit maps
$`a \mapsto \operatorname{ev}(i, \varphi(a)(x))`, the pullback subalgebra the pullback
({name}`Subalgebra.comap`) along $`\varphi` of {name}`Submodule.endPreserving` of $`p` over $`S` is
closed in $`A` ({forward}`AlgHom.isClosed_comap_endPreserving_of_eval`), requiring no topology on
$`M`.

## Main results

* {forward}`AlgHom.isClosed_comap_endPreserving_of_eval`: closedness of the pullback
  ({name}`Subalgebra.comap`) along $`\varphi` of {name}`Submodule.endPreserving` of $`p` over $`S`
  when $`p` is cut out by closed conditions $`ev i x \in C i` with continuous orbit maps.
* {forward}`AlgHom.isClosed_comap_endPreserving`: special case where $`p` is closed in a topological
  space $`M` and $`a \mapsto \varphi a x` is continuous for $`x \in p`.
* {forward}`AlgHom.isClosed_comap_endPreserving_of_eval_sum`: specialization to product algebras
  $`X \to K` whose evaluations are finite $`K`-linear combinations of coordinates.

## Attribution

Adapted and generalized from the source's lemma on closedness of the Hecke algebra (namespace
New.Patching.BaseLevel) in
[src/Lib/GaloisRep/TaylorWiles.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/TaylorWiles.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grh-commit], Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh-commit]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
-/

public section

namespace AlgHom

section Topology

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M] [TopologicalSpace A]

/-- If {lean}`p : Submodule R M` is cut out by closed conditions $`ev i x \in C i` and each orbit
map $`a \mapsto \operatorname{ev}(i, \varphi(a)(x))` is continuous for $`x \in p`, then
{lean}`(p.endPreserving S).comap φ` is closed in {lean}`A`. -/
theorem isClosed_comap_endPreserving_of_eval {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (φ : A →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (hcont : ∀ x ∈ p, ∀ i, Continuous fun a : A ↦ ev i (φ a x)) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) := by
  have hset : (((p.endPreserving S).comap φ) : Set A) =
      ⋂ (x : p) (i : ι), (fun a : A ↦ ev i (φ a x)) ⁻¹' C i := by
    ext a
    simp only [SetLike.mem_coe, Subalgebra.mem_comap, Submodule.mem_endPreserving, hp,
      Set.mem_iInter, Set.mem_preimage, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦ (hC i).preimage (hcont x x.prop i)

/-- If {lean}`p : Submodule R M` is closed in {lean}`M` and $`a \mapsto \varphi a x` is continuous
for every $`x \in p`, then {lean}`(p.endPreserving S).comap φ` is closed in {lean}`A`. -/
theorem isClosed_comap_endPreserving [TopologicalSpace M] (φ : A →ₐ[R] Module.End S M)
    (p : Submodule R M) (hp : IsClosed (p : Set M))
    (hcont : ∀ x ∈ p, Continuous fun a : A ↦ φ a x) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) :=
  isClosed_comap_endPreserving_of_eval φ p (fun _ : Unit ↦ id) (fun _ ↦ (p : Set M))
    (fun _ ↦ by simp) (fun _ ↦ hp) (fun x hx _ ↦ hcont x hx)

end Topology

section EvalSum

variable {R S M : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M] [IsScalarTower R S M]

/-- If {lean}`φ : (X → K) →ₐ[R] Module.End S M` evaluates under each $`\operatorname{ev}(i)` as a
finite {lean}`K`-linear combination $`\sum_{j \in s} t(j) \cdot c(j)` and {lean}`p` is cut out by
closed conditions $`ev i x \in C i`, then {lean}`(p.endPreserving S).comap φ` is closed in
$`X \to K`. -/
theorem isClosed_comap_endPreserving_of_eval_sum {X K ι : Type*} {E : ι → Type*}
    [Semiring K] [Algebra R K] [TopologicalSpace K]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module K (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul K (E i)]
    (φ : (X → K) →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (heval : ∀ x ∈ p, ∀ i, ∃ (s : Finset X) (c : X → E i),
      ∀ t : X → K, ev i (φ t x) = ∑ j ∈ s, t j • c j) :
    IsClosed (((p.endPreserving S).comap φ) : Set (X → K)) := by
  refine isClosed_comap_endPreserving_of_eval φ p ev C hp hC fun x hx i ↦ ?_
  obtain ⟨s, c, hs⟩ := heval x hx i
  rw [funext hs]
  exact continuous_finsetSum s fun j _ ↦ (continuous_apply j).smul continuous_const

end EvalSum

end AlgHom
