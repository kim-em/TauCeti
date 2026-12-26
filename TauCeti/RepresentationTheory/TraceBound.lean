/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Group.Defs
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.Topology.Algebra.Module.OpenIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Open-ideal membership from trace bounds on finite modules of matrices

Let $`O` be a commutative ring with a compact topology and continuous subtraction, $`G` an indexing
type, $`K` a normed $`O`-algebra with continuous $`O`-action, and
$`R : G \to \operatorname{Matrix}(m, m, K)` a family of matrices whose trace form is non-degenerate
on {name}`Submodule.span` over $`O` of {name}`Set.range` $`R` (or on {name}`Submodule.span` over
$`K` of {name}`Set.range` $`R`). For any finite $`O`-module $`T` equipped with an injective
$`O`-linear map $`u` from $`T` to $`\operatorname{Matrix}(m, m, K)` whose range lies in the
corresponding span, applying {name}`LinearMap.exists_pos_mem_smul_top_of_forall_norm_le` to
$`t \mapsto (g \mapsto \operatorname{tr}(u(t) R(g)))` shows that uniformly small traces force
$`t \in I \cdot \top` for every open ideal $`I` of $`O` (and $`\exists s : T,\ a \cdot s = t` for
every open principal ideal {name}`Ideal.span` $`\{a\}`).

## Main results

* {forward}`TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le`: uniform
  trace bound forcing $`t \in I \cdot \top` for an injective $`O`-linear map $`u` from $`T` to
  $`\operatorname{Matrix}(m, m, K)` with image in {name}`Submodule.span` over $`O` of
  {name}`Set.range` $`R`.
* {forward}`TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span`:
  the same with trace non-degeneracy and image containment assumed on
  {name}`Submodule.span` over $`K` of {name}`Set.range` $`R`.
* {forward}`TauCeti.RepresentationTheory.exists_pos_exists_smul_eq_of_forall_norm_trace_le`:
  principal-ideal specialization giving $`\exists s : T,\ a \cdot s = t` whenever {name}`Ideal.span`
  $`\{a\}` is open in $`O`.
* {forward}`TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_monoidAlgebra`:
  corollary for a finite quotient $`q`, an $`O`-algebra homomorphism from {name}`MonoidAlgebra` $`O`
  $`G` to $`T`, factoring a matrix representation $`R`, a monoid homomorphism from $`G` to
  $`\operatorname{Matrix}(m, m, K)`, through an injective $`u`, an $`O`-algebra homomorphism from
  $`T` to $`\operatorname{Matrix}(m, m, K)`.

## Attribution

Adapted and generalized from
[New.Period.exists\_pos\_mem\_pow\_of\_norm\_trace\_le][grhlean-lemma] in
[src/Lib/PadicHodge/Limit/CrystallineLimit.lean][CrystallineLimit] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`
at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[CrystallineLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grhlean-lemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean#L324
-/

public section

namespace TauCeti.RepresentationTheory

section Helpers

variable {O G K m T : Type*} [CommRing O] [Ring K] [Algebra O K]
  [Fintype m] [AddCommGroup T] [Module O T]

private def traceEval (R : G → Matrix m m K) (u : T →ₗ[O] Matrix m m K) : T →ₗ[O] G → K where
  toFun t g := (u t * R g).trace
  map_add' t₁ t₂ := by ext g; simp [add_mul]
  map_smul' r t := by ext g; simp

private lemma traceEval_ker {S : Set (Matrix m m K)} {R : G → Matrix m m K}
    {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ S, (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ S) :
    ∀ t : T, (∀ g : G, traceEval R u t g = 0) → t = 0 :=
  fun t ht ↦ hu (by simpa using hR_nondeg (u t) (hrange t) ht)

end Helpers

section TraceBound

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
  [NormedRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m]
  [AddCommGroup T] [Module O T] [Module.Finite O T]

/-- For a finite {lean}`O`-module {lean}`T`, a family of matrices {lean}`R : G → Matrix m m K` whose
trace form is non-degenerate on {lean}`Submodule.span O (Set.range R)`, and an injective
{lean}`O`-linear map {lean}`u : T →ₗ[O] Matrix m m K` with image in
{lean}`Submodule.span O (Set.range R)`, every open ideal {lean}`I : Ideal O` admits
$`\varepsilon > 0` such that $`\|\operatorname{tr}(u(t) R(g))\| \le \varepsilon` for all $`g : G`
implies $`t \in I \cdot \top`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span O (Set.range R))
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  (traceEval R u).exists_pos_mem_smul_top_of_forall_norm_le
    (traceEval_ker (S := Submodule.span O (Set.range R)) hR_nondeg hu hrange) hI

/-- Variant of {name}`exists_pos_mem_smul_top_of_forall_norm_trace_le` with trace non-degeneracy and
image containment assumed on {lean}`Submodule.span K (Set.range R)`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span K (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span K (Set.range R))
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  (traceEval R u).exists_pos_mem_smul_top_of_forall_norm_le
    (traceEval_ker (S := Submodule.span K (Set.range R)) hR_nondeg hu hrange) hI

/-- Principal-ideal specialization of {name}`exists_pos_mem_smul_top_of_forall_norm_trace_le`: when
{lean}`Ideal.span {a}` is open in {lean}`O`, uniformly small traces force divisibility by {lean}`a`
in {lean}`T`. -/
theorem exists_pos_exists_smul_eq_of_forall_norm_trace_le
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span O (Set.range R))
    {a : O} (ha : IsOpen (Ideal.span {a} : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) → ∃ s : T, a • s = t :=
  (traceEval R u).exists_pos_exists_smul_eq_of_forall_norm_le
    (traceEval_ker (S := Submodule.span O (Set.range R)) hR_nondeg hu hrange) ha

end TraceBound

section MonoidAlgebra

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
  [Monoid G]
  [NormedRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m] [DecidableEq m]
  [Ring T] [Algebra O T] [Module.Finite O T]

/-- Corollary of {name}`exists_pos_mem_smul_top_of_forall_norm_trace_le` for a finite quotient
{lean}`q : MonoidAlgebra O G →ₐ[O] T` factoring a matrix representation
{lean}`R : G →* Matrix m m K` through an injective {lean}`O`-algebra homomorphism
{lean}`u : T →ₐ[O] Matrix m m K`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_monoidAlgebra
    {R : G →* Matrix m m K} {q : MonoidAlgebra O G →ₐ[O] T} {u : T →ₐ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu_inj : Function.Injective u)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  exists_pos_mem_smul_top_of_forall_norm_trace_le (R := R) (u := u.toLinearMap) hR_nondeg hu_inj
    (fun t ↦ by
      obtain ⟨y, rfl⟩ := hq t
      rw [AlgHom.toLinearMap_apply, hu, ← MonoidAlgebra.toSubmodule_range_lift R]
      exact ⟨y, rfl⟩)
    hI

end MonoidAlgebra

end TauCeti.RepresentationTheory
