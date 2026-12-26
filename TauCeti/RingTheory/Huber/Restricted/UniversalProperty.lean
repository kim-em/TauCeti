/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.ModuleTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Topology.Algebra.Equicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of restricted series with module coefficients

Let $`A` be a semiring and $`M` an $`A`-module whose topology comes from a uniform additive group
structure and on which each fixed scalar acts continuously. With the topology of uniform convergence
of coefficients ({name}`TauCeti.Huber.restrictedMvPowerSeriesSubmoduleUniformSpace`), the module
$`M\langle T_1, \ldots, T_k\rangle` of restricted series behaves as the completed direct sum of
copies of $`M`, one for each monomial $`T^s`. This file proves the corresponding universal property.

Each monomial gives an $`A`-linear map $`m \mapsto m T^s` from $`M` to
$`M\langle T_1, \ldots, T_k\rangle`. Every restricted series $`f` is the sum $`f = \sum_s f_s T^s`
of its monomial terms in this topology
({forward (full := TauCeti.Huber.hasSum_restrictedMvPowerSeriesSubmoduleMonomial)}`hasSum_restrictedMvPowerSeriesSubmoduleMonomial`).
The target $`N` is a complete Hausdorff nonarchimedean topological $`A`-module, and $`(\varphi_s)_s`
is a family of $`A`-linear maps $`M \to N`, indexed by the monomials and equicontinuous at $`0`.
Then

```
Φ(f) = ∑ₛ φₛ(fₛ)
```

converges and defines the unique continuous $`A`-linear map
$`\Phi : M\langle T_1, \ldots, T_k\rangle \to N` with $`\Phi(m T^s) = \varphi_s(m)`. The
equicontinuity hypothesis cannot be dropped: for every continuous linear $`\Psi` out of
$`M\langle T_1, \ldots, T_k\rangle` the family $`\Psi(\cdot T^s)` is equicontinuous at $`0`
({forward (full := TauCeti.Huber.equicontinuousAt_comp_restrictedMvPowerSeriesSubmoduleMonomial)}`equicontinuousAt_comp_restrictedMvPowerSeriesSubmoduleMonomial`),
because $`m T^s` lies in the basic neighbourhood $`\{f \mid \forall t,\ f_t \in V\}` of $`0` as soon
as $`m \in V`. Continuous $`A`-linear maps out of $`M\langle T_1, \ldots, T_k\rangle` therefore
correspond exactly to such families.

The expansion $`f = \sum_s f_s T^s`, uniqueness, and the equicontinuity of $`\Psi(\cdot T^s)` hold
more generally for any uniform $`A`-module $`M` with continuous addition and fixed-scalar
multiplication; $`M` need not have additive inverses. The equicontinuity statement also needs no
additive-group structure on its target. Neither completeness nor separatedness of $`M` is used. They
are needed only for $`M\langle T_1, \ldots, T_k\rangle` itself to be complete and Hausdorff
({name (full := TauCeti.Huber.completeSpace_restrictedMvPowerSeriesSubmodule)}`completeSpace_restrictedMvPowerSeriesSubmodule`
and
{name (full := TauCeti.Huber.t2Space_restrictedMvPowerSeriesSubmodule)}`t2Space_restrictedMvPowerSeriesSubmodule`).
The completeness and the nonarchimedean property of $`N` are what make the sums
$`\sum_s \varphi_s(f_s)` converge, and they are not needed for uniqueness
({forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule_linearMap_ext_of_continuous)}`restrictedMvPowerSeriesSubmodule_linearMap_ext_of_continuous`).

This is the module-coefficient counterpart of the universal property of the ring
$`A\langle T_1, \ldots, T_k\rangle` (Wedhorn, Proposition 5.50,
{name (scope := "TauCeti.RingTheory.Huber.WeightedEval.UniversalProperty")}`TauCeti.Huber.existsUnique_continuous_ringHom_weightedRestrictedSubring`).
That statement concerns the multiplicative structure, which $`M\langle T_1, \ldots, T_k\rangle` does
not have, so neither result implies the other.

## Main definitions

* {name}`TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMonomial`: the monomial map
  $`m \mapsto m T^s`, an $`A`-linear map $`M \to_{A} M\langle T_1, \ldots, T_k\rangle`.
* {forward}`TauCeti.Huber.restrictedMvPowerSeriesSubmoduleLift`: the map
  $`f \mapsto \sum_s \varphi_s(f_s)` out of $`M\langle T_1, \ldots, T_k\rangle` induced by an
  equicontinuous family $`(\varphi_s)_s`.

## Main results

* {forward}`TauCeti.Huber.hasSum_restrictedMvPowerSeriesSubmoduleMonomial`: every restricted series
  is the sum of its monomial terms.
* {name}`TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_monomial`: the functoriality of
  $`M \mapsto M\langle T_1, \ldots, T_k\rangle` acts on monomials through their coefficients.
* {forward}`TauCeti.Huber.restrictedMvPowerSeriesSubmodule_linearMap_ext_of_continuous`: a
  continuous linear map out of $`M\langle T_1, \ldots, T_k\rangle` into a Hausdorff module is
  determined by its values on monomials.
* {forward}`TauCeti.Huber.continuous_restrictedMvPowerSeriesSubmoduleLift` and
  {forward}`TauCeti.Huber.restrictedMvPowerSeriesSubmoduleLift_monomial`: the lift is continuous and
  takes the prescribed values on monomials.
* {forward}`TauCeti.Huber.existsUnique_continuous_linearMap_restrictedMvPowerSeriesSubmodule`: the
  universal property.
* {forward}`TauCeti.Huber.equicontinuousAt_comp_restrictedMvPowerSeriesSubmoduleMonomial`: its
  converse, that every continuous linear map out of $`M\langle T_1, \ldots, T_k\rangle` arises from
  an equicontinuous family.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, §5.6 and Proposition 5.50.
-/

public section

open Filter Topology Uniformity

namespace TauCeti.Huber

section General

variable {k : ℕ} {A M : Type*} [Semiring A] [AddCommMonoid M] [TopologicalSpace M] [Module A M]
  [ContinuousAdd M] [ContinuousConstSMul A M]

section Lift

variable {N : Type*} [AddCommGroup N] [UniformSpace N] [Module A N]

/-- The terms $`\varphi_s(f_s)` tend to $`0`, because the coefficients $`f_s` do and the
$`\varphi_s` are equicontinuous at $`0`. -/
private theorem tendsto_cofinite_apply_coeff {φ : (Fin k →₀ ℕ) → M →ₗ[A] N}
    (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) (f : restrictedMvPowerSeriesSubmodule k A M) :
    Tendsto (fun s ↦ φ s (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s)) cofinite
      (𝓝 0) := fun W hW ↦ mem_map.mpr <| by
  filter_upwards [(isRestricted_iff.mp (mem_restrictedMvPowerSeriesSubmodule.mp
      f.property)).eventually
    (hφ.eventually_forall_apply_mem hW)] with s hs
  exact hs s

variable [IsUniformAddGroup N] [ContinuousConstSMul A N] [T2Space N] [CompleteSpace N]
  [NonarchimedeanAddGroup N]

/-- The linear map $`f \mapsto \sum_s \varphi_s(f_s)` out of $`M\langle T_1, \ldots, T_k\rangle`
induced by a family of linear maps $`\varphi_s : M \to N` equicontinuous at $`0`, into a complete
Hausdorff nonarchimedean module. It sends $`m T^s` to $`\varphi_s(m)`
({forward}`restrictedMvPowerSeriesSubmoduleLift_monomial`). When {lean}`M` is a uniform additive
group it is continuous for the topology of uniform convergence of coefficients
({forward}`continuous_restrictedMvPowerSeriesSubmoduleLift`), and it is the unique continuous linear
map sending $`m T^s` to $`\varphi_s(m)`
({forward}`existsUnique_continuous_linearMap_restrictedMvPowerSeriesSubmodule`). -/
noncomputable def restrictedMvPowerSeriesSubmoduleLift (φ : (Fin k →₀ ℕ) → M →ₗ[A] N)
    (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) :
    restrictedMvPowerSeriesSubmodule k A M →ₗ[A] N where
  toFun f := ∑' s, φ s (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s)
  map_add' f g := by
    have hf := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_cofinite_apply_coeff hφ f)
    have hg := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_cofinite_apply_coeff hφ g)
    rw [← (hf.hasSum.add hg.hasSum).tsum_eq]
    exact tsum_congr fun s ↦ map_add (φ s) _ _
  map_smul' a f := by
    have hf := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_cofinite_apply_coeff hφ f)
    rw [RingHom.id_apply, ← (hf.hasSum.const_smul a).tsum_eq]
    exact tsum_congr fun s ↦ map_smul (φ s) _ _

/-- The lift of $`(\varphi_s)_s` sends {lean}`f` to the sum of the terms $`\varphi_s(f_s)`. -/
theorem hasSum_restrictedMvPowerSeriesSubmoduleLift {φ : (Fin k →₀ ℕ) → M →ₗ[A] N}
    (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) (f : restrictedMvPowerSeriesSubmodule k A M) :
    HasSum (fun s ↦ φ s (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s))
      (restrictedMvPowerSeriesSubmoduleLift φ hφ f) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_cofinite_apply_coeff hφ f)).hasSum

/-- The lift of $`(\varphi_s)_s` sends the monomial $`m T^s` to $`\varphi_s(m)`. -/
@[simp]
theorem restrictedMvPowerSeriesSubmoduleLift_monomial {φ : (Fin k →₀ ℕ) → M →ₗ[A] N}
    (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) (s : Fin k →₀ ℕ) (m : M) :
    restrictedMvPowerSeriesSubmoduleLift φ hφ (restrictedMvPowerSeriesSubmoduleMonomial s m) =
      φ s m := by
  refine (hasSum_restrictedMvPowerSeriesSubmoduleLift hφ _).unique ?_
  simpa using hasSum_single (f := fun t ↦ φ t ((Pi.single s m : (Fin k →₀ ℕ) → M) t)) s
    fun t ht ↦ by simp [ht]

end Lift

end General

section Uniform

variable {k : ℕ} {A M : Type*} [Semiring A] [AddCommMonoid M] [UniformSpace M] [ContinuousAdd M]
  [Module A M] [ContinuousConstSMul A M]

/-- *Every restricted series is the sum of its monomial terms*: $`f = \sum_s f_s T^s` for the
topology of uniform convergence of coefficients. -/
theorem hasSum_restrictedMvPowerSeriesSubmoduleMonomial
    (f : restrictedMvPowerSeriesSubmodule k A M) :
    letI := restrictedMvPowerSeriesSubmoduleUniformSpace k A M;
    HasSum (fun s ↦ restrictedMvPowerSeriesSubmoduleMonomial s
      (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s)) f := by
  let := restrictedMvPowerSeriesSubmoduleUniformSpace k A M
  -- Keep the coefficient function at its function type, so that `Pi.single` sums simplify.
  set a : (Fin k →₀ ℕ) → M := ((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M)
  rw [HasSum, SummationFilter.unconditional_filter,
    isUniformInducing_restrictedMvPowerSeriesSubmodule_coefficients.isInducing.tendsto_nhds_iff]
  refine (UniformFun.hasBasis_nhds (Fin k →₀ ℕ) M (UniformFun.ofFun a)).tendsto_right_iff.mpr
    fun V hV ↦ ?_
  have hfin := eventually_cofinite.mp
    ((isRestricted_iff.mp (mem_restrictedMvPowerSeriesSubmodule.mp f.property)).eventually
      (mem_nhds_right 0 hV))
  filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS t
  -- Reading off the coefficient at `t` is additive, so it commutes with the partial sum.
  let c : restrictedMvPowerSeriesSubmodule k A M →ₗ[A] M :=
    (LinearMap.proj t).comp (restrictedMvPowerSeriesSubmodule k A M).subtype
  have hc : (((∑ s ∈ S, restrictedMvPowerSeriesSubmoduleMonomial s (a s) :
      restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) t =
      ∑ s ∈ S, (Pi.single s (a s) : (Fin k →₀ ℕ) → M) t :=
    (map_sum c _ S).trans <| Finset.sum_congr rfl fun s _ ↦
      coeff_restrictedMvPowerSeriesSubmoduleMonomial s (a s) t
  -- The partial sum over `S` agrees with `f` on `S` and vanishes off `S`.
  -- Expose the coefficient function inside `UniformFun.toFun`; simplification cannot cross
  -- the semireducible `MvPowerSeries` wrapper at module coefficients to apply `hc`.
  change (a t, (((∑ s ∈ S, restrictedMvPowerSeriesSubmoduleMonomial s (a s) :
      restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) t) ∈ V
  rw [hc, Finset.sum_pi_single]
  by_cases ht : t ∈ S
  · simpa [ht] using refl_mem_uniformity hV
  · have : t ∉ hfin.toFinset := fun h ↦ ht (hS h)
    simpa [ht] using this

/-- *A continuous linear map out of $`M\langle T_1, \ldots, T_k\rangle` is determined by its values
on monomials*, since every restricted series is the sum of its monomial terms. -/
theorem restrictedMvPowerSeriesSubmodule_linearMap_ext_of_continuous {N : Type*}
    [AddCommMonoid N] [TopologicalSpace N] [T2Space N] [Module A N] :
    letI := restrictedMvPowerSeriesSubmoduleUniformSpace k A M;
    ∀ {Ψ Ψ' : restrictedMvPowerSeriesSubmodule k A M →ₗ[A] N}, Continuous Ψ → Continuous Ψ' →
      (∀ s m, Ψ (restrictedMvPowerSeriesSubmoduleMonomial s m) =
        Ψ' (restrictedMvPowerSeriesSubmoduleMonomial s m)) → Ψ = Ψ' := by
  let := restrictedMvPowerSeriesSubmoduleUniformSpace k A M
  intro Ψ Ψ' hΨ hΨ' h
  ext f
  have hf := hasSum_restrictedMvPowerSeriesSubmoduleMonomial f
  exact (hf.map Ψ hΨ).unique (by simpa only [Function.comp_def, h] using hf.map Ψ' hΨ')

/-- *The converse of the universal property*: the values $`\Psi(m T^s)` of a continuous linear map
{lean}`Ψ` out of $`M\langle T_1, \ldots, T_k\rangle` form a family of linear maps $`M \to N`
equicontinuous at $`0`. -/
theorem equicontinuousAt_comp_restrictedMvPowerSeriesSubmoduleMonomial {N : Type*}
    [AddCommMonoid N] [UniformSpace N] [Module A N] :
    letI := restrictedMvPowerSeriesSubmoduleUniformSpace k A M;
    ∀ {Ψ : restrictedMvPowerSeriesSubmodule k A M →ₗ[A] N}, Continuous Ψ →
      EquicontinuousAt (fun s ↦ ⇑(Ψ ∘ₗ restrictedMvPowerSeriesSubmoduleMonomial s)) 0 := by
  let := restrictedMvPowerSeriesSubmoduleUniformSpace k A M
  intro Ψ hΨ U hU
  have hΨW : Ψ ⁻¹' {y | (0, y) ∈ U} ∈ 𝓝 0 :=
    hΨ.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact mem_nhds_left 0 hU)
  obtain ⟨V, hV, hVW⟩ := hasBasis_nhds_zero_restrictedMvPowerSeriesSubmodule.mem_iff.mp hΨW
  filter_upwards [hV] with m hm s
  -- The monomial `m Tˢ` has every coefficient in `V`: `m` at `s` and `0` elsewhere.
  have hmono : ∀ t, (((restrictedMvPowerSeriesSubmoduleMonomial (A := A) s m :
      restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) :
        (Fin k →₀ ℕ) → M) t ∈ V := fun t ↦ by
    by_cases ht : t = s
    · simpa [ht] using hm
    · simpa [ht] using mem_of_mem_nhds hV
  simpa using hVW hmono

end Uniform

variable {k : ℕ} {A M : Type*} [Semiring A] [AddCommGroup M] [UniformSpace M]
  [IsUniformAddGroup M] [Module A M] [ContinuousConstSMul A M]

section Lift

variable {N : Type*} [AddCommGroup N] [UniformSpace N] [IsUniformAddGroup N] [Module A N]
  [ContinuousConstSMul A N] [T2Space N] [CompleteSpace N] [NonarchimedeanAddGroup N]

/-- The lift of $`(\varphi_s)_s` is continuous for the topology of uniform convergence of
coefficients. -/
theorem continuous_restrictedMvPowerSeriesSubmoduleLift {φ : (Fin k →₀ ℕ) → M →ₗ[A] N}
    (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) :
    letI := restrictedMvPowerSeriesSubmoduleUniformSpace k A M;
    Continuous (restrictedMvPowerSeriesSubmoduleLift φ hφ) := by
  let := restrictedMvPowerSeriesSubmoduleUniformSpace k A M
  have := isUniformAddGroup_restrictedMvPowerSeriesSubmodule (k := k) (A := A) (M := M)
  refine continuous_of_continuousAt_zero (restrictedMvPowerSeriesSubmoduleLift φ hφ) ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  -- Shrink `U` to an open subgroup `W`; a sum of terms in `W` stays in the closed set `W`.
  obtain ⟨W, hWU⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  obtain ⟨V, hV, hVW⟩ := eventually_iff_exists_mem.mp
    (hφ.eventually_forall_apply_mem (W.isOpen.mem_nhds W.zero_mem))
  refine mem_map.mpr <| mem_of_superset
    (hasBasis_nhds_zero_restrictedMvPowerSeriesSubmodule.mem_of_mem hV) fun f hf ↦ hWU ?_
  exact tsum_mem W.isClosed fun s ↦ hVW _ (hf s) s

/-- *The universal property of $`M\langle T_1, \ldots, T_k\rangle`.* A family of {lean}`A`-linear
maps $`\varphi_s : M \to N`, one for each monomial and equicontinuous at $`0`, into a complete
Hausdorff nonarchimedean module extends uniquely to a continuous {lean}`A`-linear map
$`M\langle T_1, \ldots, T_k\rangle \to N` sending $`m T^s` to $`\varphi_s(m)`. -/
theorem existsUnique_continuous_linearMap_restrictedMvPowerSeriesSubmodule
    (φ : (Fin k →₀ ℕ) → M →ₗ[A] N) (hφ : EquicontinuousAt (fun s ↦ ⇑(φ s)) 0) :
    letI := restrictedMvPowerSeriesSubmoduleUniformSpace k A M;
    ∃! Ψ : restrictedMvPowerSeriesSubmodule k A M →ₗ[A] N,
      Continuous Ψ ∧ ∀ s m, Ψ (restrictedMvPowerSeriesSubmoduleMonomial s m) = φ s m := by
  let := restrictedMvPowerSeriesSubmoduleUniformSpace k A M
  refine ⟨restrictedMvPowerSeriesSubmoduleLift φ hφ,
    ⟨continuous_restrictedMvPowerSeriesSubmoduleLift hφ,
      restrictedMvPowerSeriesSubmoduleLift_monomial hφ⟩, fun Ψ ⟨hΨ, h⟩ ↦ ?_⟩
  exact restrictedMvPowerSeriesSubmodule_linearMap_ext_of_continuous hΨ
    (continuous_restrictedMvPowerSeriesSubmoduleLift hφ) fun s m ↦ by simp [h]

end Lift

end TauCeti.Huber
