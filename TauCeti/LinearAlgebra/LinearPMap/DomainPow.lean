/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Domains of the iterates of a partially defined linear map

A partially defined linear map $`A` from $`E` to itself over $`R` cannot in general be composed with
itself: {name}`LinearPMap.comp` asks for $`A x \in D(A)` at every $`x \in D(A)`, which is exactly
what fails for an unbounded operator. What always makes sense is the _domain_ of the $`n`-th
iterate,

$`D(A^0) = E`,  $`D(A^{n+1}) = \{x \in D(A) \mid A x \in D(A^n)\}`,

the largest submodule on which $`A` may be applied $`n` times in succession. This file defines it
and develops its elementary structure: it shrinks as $`n` grows, $`D(A^1)` is $`D(A)`, and $`A` maps
$`D(A^{n+1})` into $`D(A^n)`.

The intended consumer is the theory of strongly continuous semigroups, where $`D(A^n)` for the
infinitesimal generator $`A` is the space of vectors whose orbit is $`n` times continuously
differentiable, and where the density of every $`D(A^n)` is the standard regularisation statement.

## Main declarations

* {forward}`LinearPMap.domainPow`: the submodule $`D(A^n)`, written
  {forward_lean (ns := LinearPMap)}`fun {R E : Type} [Ring R] [AddCommGroup E] [Module R E] (A : E →ₗ.[R] E) (n : ℕ) => A.domainPow n`.
* {forward}`LinearPMap.mem_domainPow_succ`: the recursive membership criterion defining it.
* {forward}`LinearPMap.domainPow_antitone`: $`D(A^n)` decreases with $`n`.
* {forward}`LinearPMap.apply_mem_domainPow`: $`A` maps $`D(A^{n+1})` into $`D(A^n)`.
* {forward}`LinearPMap.map_mem_domainPow_of_intertwines`: transport along arbitrary intertwiners.
* {forward}`LinearPMap.isInvariant_iInf_domainPow`: invariance of the intersection of all iterated
  domains.
-/

public section

namespace LinearPMap

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The domain $`D(A^n)` of the $`n`-th iterate of a partially defined linear map {lean}`A`: the
submodule of vectors to which {lean}`A` may be applied $`n` times in succession. -/
def domainPow (A : E →ₗ.[R] E) : ℕ → Submodule R E
  | 0 => ⊤
  | n + 1 => Submodule.map A.domain.subtype ((domainPow A n).comap A.toFun)

@[simp]
theorem domainPow_zero (A : E →ₗ.[R] E) : domainPow A 0 = ⊤ := (rfl)

theorem domainPow_succ (A : E →ₗ.[R] E) (n : ℕ) :
    domainPow A (n + 1) = Submodule.map A.domain.subtype ((domainPow A n).comap A.toFun) :=
  (rfl)

/-- Membership in $`D(A^{n+1})`: a vector of $`D(A)` whose image under {lean}`A` lies in $`D(A^n)`.
-/
@[simp]
theorem mem_domainPow_succ {A : E →ₗ.[R] E} {n : ℕ} {x : E} :
    x ∈ domainPow A (n + 1) ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ ∈ domainPow A n := by
  rw [domainPow_succ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hAx⟩
    exact ⟨⟨x, hx⟩, hAx, rfl⟩

@[simp]
theorem domainPow_one (A : E →ₗ.[R] E) : domainPow A 1 = A.domain := by
  ext x
  simp [mem_domainPow_succ]

theorem domainPow_succ_le (A : E →ₗ.[R] E) (n : ℕ) : domainPow A (n + 1) ≤ domainPow A n := by
  induction n with
  | zero => rw [domainPow_zero]; exact le_top
  | succ n ih =>
      intro x hx
      obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
      exact mem_domainPow_succ.mpr ⟨hxd, ih hAx⟩

/-- The iterated domains $`D(A^n)` decrease as the iteration count increases. -/
theorem domainPow_antitone (A : E →ₗ.[R] E) : Antitone (domainPow A) :=
  antitone_nat_of_succ_le (domainPow_succ_le A)

theorem domainPow_succ_le_domain (A : E →ₗ.[R] E) (n : ℕ) : domainPow A (n + 1) ≤ A.domain := by
  rw [← domainPow_one A]
  exact domainPow_antitone A (Nat.succ_le_succ (Nat.zero_le n))

/-- {lean}`A` maps $`D(A^{n+1})` into $`D(A^n)`. -/
theorem apply_mem_domainPow {A : E →ₗ.[R] E} {n : ℕ} {x : E} (hx : x ∈ domainPow A (n + 1)) :
    A ⟨x, domainPow_succ_le_domain A n hx⟩ ∈ domainPow A n :=
  (mem_domainPow_succ.mp hx).choose_spec

variable {S F : Type*} [Ring S] [AddCommGroup F] [Module S F]

/-- A domain-preserving intertwiner maps each natural iterated domain
into the corresponding target iterated domain. -/
theorem map_mem_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[S] F) (T : E → F)
    (hD : ∀ x (_hx : x ∈ A.domain), T x ∈ B.domain)
    (hT : ∀ x (hx : x ∈ A.domain), B ⟨T x, hD x hx⟩ = T (A ⟨x, hx⟩))
    {n : ℕ} {x : E} (hx : x ∈ A.domainPow n) : T x ∈ B.domainPow n := by
  induction n generalizing x with
  | zero => rw [domainPow_zero]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
    refine mem_domainPow_succ.mpr ⟨hD x hxd, ?_⟩
    rw [hT x hxd]
    exact ih hAx

/-- A domain-preserving intertwiner maps the intersection of all natural iterated domains. -/
theorem map_mem_iInf_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[S] F) (T : E → F)
    (hD : ∀ x (_hx : x ∈ A.domain), T x ∈ B.domain)
    (hT : ∀ x (hx : x ∈ A.domain), B ⟨T x, hD x hx⟩ = T (A ⟨x, hx⟩))
    {x : E} (hx : x ∈ ⨅ n : ℕ, A.domainPow n) : T x ∈ ⨅ n : ℕ, B.domainPow n :=
  (Submodule.mem_iInf _).mpr fun n =>
    map_mem_domainPow_of_intertwines A B T hD hT ((Submodule.mem_iInf _).mp hx n)

/-- The intersection of all natural iterated domains is invariant under the original action. -/
theorem isInvariant_iInf_domainPow (A : E →ₗ.[R] E) :
    A.IsInvariant (⨅ n : ℕ, A.domainPow n) := by
  rw [isInvariant_iff]
  intro x hx
  exact (Submodule.mem_iInf _).mpr fun n =>
    apply_mem_domainPow (A := A) ((Submodule.mem_iInf _).mp hx (n + 1))

end LinearPMap

end
