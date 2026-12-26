/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence and rank bounds for derived complete modules

Let $`R` be a commutative ring, $`I` an ideal of $`R`, $`f \in I`, and $`M` a derived $`I`-complete
$`R`-module ({name}`TauCeti.IsDerivedComplete`). Let $`A` be an $`R`-algebra, $`N` an $`A`-module,
and $`g \colon A \otimes_R M \to N` an $`A`-linear map whose kernel is $`f`-divisible
($`\ker(g) \le f \cdot \ker(g)` as $`R`-submodules).

By derived Nakayama ({name}`TauCeti.IsDerivedComplete.apply_eq_zero_of_le_pointwise_smul`), for
every $`R`-linear functional $`\varphi \colon A \to R`, the contraction
$`a \otimes m \mapsto \varphi(a) \cdot m` vanishes on $`\ker(g)`. When $`A` admits a separating
family of $`R`-linear functionals $`\operatorname{coord} \colon \iota \to (A \to R)` (for instance,
a basis or an adic topological basis via
{name (scope := "TauCeti.RingTheory.AdicCompletion.TopologicalBasis")}`TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`),
$`g` preserves linear independence on $`1 \otimes M`:

* {forward}`TauCeti.IsDerivedComplete.linearIndependent_map_one_tmul`:
  $`j \mapsto g(1 \otimes v(j))` is $`A`-linearly independent whenever $`v : \kappa \to M` is
  $`R`-linearly independent.
* {forward}`TauCeti.IsDerivedComplete.lift_rank_le_of_ker_divisible`,
  {forward}`TauCeti.IsDerivedComplete.rank_le_of_ker_divisible`: when $`A` is nontrivial,
  $`\operatorname{rank}_R(M) \le \operatorname{rank}_A(N)`.
* {forward}`TauCeti.IsDerivedComplete.rank_lt_aleph0_of_finite`: if $`A` satisfies the strong rank
  condition and $`N` is finitely generated over $`A`, then $`\operatorname{rank}_R(M) < \aleph_0`.
* {forward}`TauCeti.IsDerivedComplete.injective_of_ker_divisible_of_free`: if $`M` is free over
  $`R`, then $`g` is injective.

## References

* ShortProof, the file grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean in
  {url}`https://github.com/lsernau/grh-lean/tree/cf8d57980d503952316f62ee86a46790e7d60e8c`,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The coordinate-contraction argument for preserving
  linear independence and bounding rank follows the linear-independence step of
  [`New.Variety.bijective_pullₗ_toCrysBaseChange`][ComparisonMap-1109].

[ComparisonMap-1109]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean#L1109
-/

public section

open TensorProduct
open scoped Pointwise

namespace TauCeti.IsDerivedComplete

universe uR uM uA uN uι uκ

variable {R : Type uR} [CommRing R] {I : Ideal R} {f : R}
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {A : Type uA} [Ring A] [Algebra R A]

section General

variable {N : Type uN} [AddCommGroup N] [Module A N]

/-- *Preservation of linear independence across a divisible-kernel base-change map.* Let {lean}`M`
be a derived {lean}`I`-complete {lean}`R`-module, $`f \in I`, and {lean}`g : A ⊗[R] M →ₗ[A] N` an
{lean}`A`-linear map with {lean}`f`-divisible kernel. If {lean}`A` admits a separating family of
{lean}`R`-linear functionals {lean}`coord : ι → A →ₗ[R] R`, then for every {lean}`R`-linearly
independent family $`v : \kappa \to M`, the family $`j \mapsto g(1 \otimes v(j))` is
{lean}`A`-linearly independent in {lean}`N`. -/
theorem linearIndependent_map_one_tmul (hM : IsDerivedComplete I M) (hf : f ∈ I)
    (g : A ⊗[R] M →ₗ[A] N)
    (hker : (LinearMap.ker g).restrictScalars R ≤ f • (LinearMap.ker g).restrictScalars R)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0)
    {κ : Type uκ} {v : κ → M} (hv : LinearIndependent R v) :
    LinearIndependent A fun j : κ ↦ g (1 ⊗ₜ[R] v j) := by
  rw [linearIndependent_iff']
  intro s a hsum j hj
  refine hcoord (a j) fun i ↦ linearIndependent_iff'.mp hv s (fun k ↦ coord i (a k)) ?_ j hj
  have hz : ∑ k ∈ s, a k ⊗ₜ[R] v k ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sum]
    simpa only [← map_smul g, smul_tmul', smul_eq_mul, mul_one] using hsum
  have hω := hM.apply_eq_zero_of_le_pointwise_smul hf
    (TensorProduct.lift (LinearMap.lsmul R M ∘ₗ coord i)) hker hz
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearMap.lsmul_apply] using hω

/-- Universe-polymorphic rank bound: under the hypotheses of
{name}`TauCeti.IsDerivedComplete.linearIndependent_map_one_tmul`, when {lean}`A` is nontrivial the
{lean}`R`-rank of {lean}`M` is at most the {lean}`A`-rank of {lean}`N`. -/
theorem lift_rank_le_of_ker_divisible [Nontrivial A] (hM : IsDerivedComplete I M) (hf : f ∈ I)
    (g : A ⊗[R] M →ₗ[A] N)
    (hker : (LinearMap.ker g).restrictScalars R ≤ f • (LinearMap.ker g).restrictScalars R)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Cardinal.lift.{uN} (Module.rank R M) ≤ Cardinal.lift.{uM} (Module.rank A N) := by
  rw [Module.rank_def, Cardinal.lift_iSup Cardinal.bddAbove_of_small]
  refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
  exact (hM.linearIndependent_map_one_tmul hf g hker coord hcoord hs).cardinal_lift_le_rank

/-- If {lean}`M` is derived {lean}`I`-complete, {lean}`A` satisfies the strong rank condition with
separating {lean}`R`-linear functionals, and {lean}`g : A ⊗[R] M →ₗ[A] N` has {lean}`f`-divisible
kernel ($`f \in I`) with {lean}`N` finitely generated over {lean}`A`, then {lean}`M` has finite
{lean}`R`-rank ({lean}`Module.rank R M < Cardinal.aleph0`). -/
theorem rank_lt_aleph0_of_finite [StrongRankCondition A] [Module.Finite A N]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : (LinearMap.ker g).restrictScalars R ≤ f • (LinearMap.ker g).restrictScalars R)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Module.rank R M < Cardinal.aleph0 :=
  Cardinal.lift_lt_aleph0.mp
    ((hM.lift_rank_le_of_ker_divisible hf g hker coord hcoord).trans_lt
      (Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 A N)))

/-- If {lean}`M` is a free derived {lean}`I`-complete {lean}`R`-module and {lean}`A` admits
separating {lean}`R`-linear functionals, then any {lean}`A`-linear map {lean}`g : A ⊗[R] M →ₗ[A] N`
with {lean}`f`-divisible kernel ($`f \in I`) is injective. -/
theorem injective_of_ker_divisible_of_free [Module.Free R M]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : (LinearMap.ker g).restrictScalars R ≤ f • (LinearMap.ker g).restrictScalars R)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Function.Injective g := by
  let b := Module.Free.chooseBasis R M
  let bA := b.baseChange A
  have hindep : LinearIndependent A (g ∘ bA) := by
    simpa only [Function.comp_def, bA, Module.Basis.baseChange_apply] using
      hM.linearIndependent_map_one_tmul hf g hker coord hcoord b.linearIndependent
  exact g.injective_of_linearIndependent bA.span_eq hindep

end General

/-- Same-universe specialization of {name}`TauCeti.IsDerivedComplete.lift_rank_le_of_ker_divisible`:
{lean}`Module.rank R M ≤ Module.rank A N`. -/
theorem rank_le_of_ker_divisible [Nontrivial A] {N : Type uM} [AddCommGroup N] [Module A N]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : (LinearMap.ker g).restrictScalars R ≤ f • (LinearMap.ker g).restrictScalars R)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Module.rank R M ≤ Module.rank A N := by
  simpa only [Cardinal.lift_id] using hM.lift_rank_le_of_ker_divisible hf g hker coord hcoord

end TauCeti.IsDerivedComplete
