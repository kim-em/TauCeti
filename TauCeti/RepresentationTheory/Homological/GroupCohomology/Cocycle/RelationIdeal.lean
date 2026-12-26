/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.Augmentation.Lift
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Augmentation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

import TauCeti.RepresentationTheory.Intertwining

set_option doc.verso true

/-!
# Ribet cocycles vanish on the augmentation ideal of the relations

Let $`G` be a group, $`k` a commutative ring, $`R` a $`k`-algebra and $`u : G \to R` a
homomorphism, extended to the $`k`-algebra map $`u : k[G] \to R` ({name}`MonoidAlgebra.lift`). For
a family of representations $`u_x : G \to \mathrm{GL}_n(k)` take $`R = \prod_x M_n(k)` and
$`u = (u_x)_x`; then $`u(g) - 1` is the family $`(u_x(g) - 1)_x`, and the kernel of $`u` on
$`k[G]` is the intersection of the kernels of the $`u_x`. Let $`I \subseteq k[G]` be the
augmentation ideal and $`\mathfrak{k} = \ker u`, a two-sided ideal. Let $`\rho` be a
representation of $`G` on a $`k`-module $`V`, extended to $`k[G]`
({name}`Representation.asAlgebraHom`). The Ribet cocycles relative to $`g \mapsto u(g) - 1`
({name}`TauCeti.ribetCocycles`) are the cocycles $`c` with $`\sum_g \theta_g \cdot c(g) = 0`
whenever $`\sum_g \theta_g (u(g) - 1) = 0`.

A cocycle $`c` is the same as a $`k[G]`-linear map $`\varphi_c : I \to V` with
$`\varphi_c([g] - 1) = c(g)`
({name}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom`). Every element of $`I` is
$`\sum_g \theta_g ([g] - 1)`, and
$`u(\sum_g \theta_g ([g] - 1)) = \sum_g \theta_g (u(g) - 1)`; so $`c` is a Ribet cocycle exactly
when $`\varphi_c` vanishes on $`I \cap \mathfrak{k}`, the kernel of the restriction of $`u` to $`I`
({name}`TauCeti.AugmentationIdeal.lift`). For $`a \in \mathfrak{k}` the element $`a([g] - 1)` lies
in $`I \cap \mathfrak{k}`, and $`\varphi_c(a([g] - 1)) = a \cdot c(g)`: the values of a Ribet
cocycle are killed by $`\mathfrak{k}`. The map $`\varphi` of the coboundary
$`g \mapsto \rho(g) v - v` is $`y \mapsto y \cdot v`, so this coboundary is a Ribet cocycle exactly
when $`I \cap \mathfrak{k}` kills $`v`; this gives the Ribet cocycles whose class in $`H^1(G, V)`
is $`0`, and shows that every coboundary is a Ribet cocycle when $`\rho` kills $`\mathfrak{k}`. The
quotient $`I / (I \cap \mathfrak{k})` is the span $`\mathfrak{M}` of the $`u(g) - 1`
({name}`TauCeti.AugmentationIdeal.quotKerLiftEquiv`), the module on which
{name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.UniversalClass")}`TauCeti.mem_ribetCocycles_iff_exists_intertwiningMap`
describes the Ribet cocycles as equivariant maps $`\mathfrak{M} \to V`.

## Main results

* {forward}`TauCeti.mem_ribetCocycles_iff_linearCombination_eq_zero`: a one-cocycle is a Ribet
  cocycle exactly when it obeys the scalar relations of $`z`.
* {forward}`TauCeti.mem_ribetCocycles_iff_ker_lift_le`: a cocycle is a Ribet cocycle exactly when
  its homomorphism $`I \to V` vanishes on $`I \cap \mathfrak{k}`.
* {forward}`TauCeti.asAlgebraHom_apply_eq_zero_of_mem_ribetCocycles`: the values of a Ribet cocycle
  are killed by $`\mathfrak{k}`.
* {forward}`TauCeti.d₀₁_hom_mem_ribetCocycles_iff`: the coboundary of $`v` is a Ribet cocycle
  exactly when $`I \cap \mathfrak{k}` kills $`v`.
* {forward}`TauCeti.mem_ribetCocycles_iff_of_comp_eq_d₀₁`: for an injective $`f : V \to X`, a
  cocycle $`c` with $`f \circ c` the coboundary of $`y \in X` is a Ribet cocycle exactly when
  $`I \cap \mathfrak{k}` kills $`y`.
* {forward}`TauCeti.H1π_eq_zero_iff_of_mem_ribetCocycles`: a Ribet cocycle has class $`0` exactly
  when it is the coboundary of an element killed by $`I \cap \mathfrak{k}`.
* {forward}`TauCeti.d₀₁_hom_mem_ribetCocycles_of_ker_le`: if $`\rho` kills $`\mathfrak{k}`, every
  coboundary is a Ribet cocycle.

## References

* K. A. Ribet, _A modular construction of unramified p-extensions of Q(μ\_p)_, Invent. Math. 34
  (1976), 151–162.
* The folder [grh][grh-dir] of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, whose Ribet cocycles are
  [New.Selmer.ribetCocyclesIn][ribetCocyclesIn].

[grh-dir]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
[ribetCocyclesIn]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L359
-/

public section

open groupCohomology Rep TauCeti.AugmentationIdeal

universe u

namespace TauCeti

/-- A one-cocycle {lean}`c` is a Ribet cocycle relative to {lean}`z` exactly when it obeys every
scalar relation of {lean}`z`: $`\sum_g \theta_g \cdot c g = 0` whenever
$`\sum_g \theta_g \cdot z g = 0`. -/
theorem mem_ribetCocycles_iff_linearCombination_eq_zero {k G : Type u} {W M : Type*}
    [CommRing k] [Group G] [AddCommGroup W] [Module k W] {σ : Representation k G W}
    [AddCommMonoid M] [Module k M] {z : G → M} (c : cocycles₁ (Rep.of σ)) :
    ⇑c ∈ ribetCocycles k W z (fun g ↦ σ g) ∅ ↔ ∀ θ : G →₀ k,
      Finsupp.linearCombination k z θ = 0 → Finsupp.linearCombination k c θ = 0 := by
  rw [mem_ribetCocycles_iff]
  refine ⟨fun hc ↦ hc.2.2, fun hrel ↦ ⟨fun g h ↦ ?_, fun _ hg ↦ hg.elim, hrel⟩⟩
  simp [cocycles₁_map_mul, add_comm]

variable {k G V : Type u} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {R : Type*} [Ring R] [Algebra k R] {u : G →* R}

/-- *Ribet cocycles are the cocycles whose homomorphism vanishes on $`I_G \cap \ker u`.* A cocycle
{lean}`c` is a Ribet cocycle relative to $`g \mapsto u g - 1` exactly when the homomorphism
$`\varphi_c : I_G \to V`, $`\varphi_c ([g] - 1) = c g`, vanishes on the elements of the augmentation
ideal killed by the algebra map of {lean}`u`. -/
theorem mem_ribetCocycles_iff_ker_lift_le (c : cocycles₁ (Rep.of ρ)) :
    ⇑c ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅ ↔
      LinearMap.ker (AugmentationIdeal.lift k u) ≤
        LinearMap.ker (cocycles₁LinearEquivAugmentationIdealHom (Rep.of ρ) c).hom.toLinearMap := by
  rw [mem_ribetCocycles_iff_linearCombination_eq_zero]
  refine ⟨fun hrel y hy ↦ ?_, fun h θ hθ ↦ ?_⟩
  · -- Write `y = ∑_g θ_g ([g] - 1)`; then `u y = ∑_g θ_g (u g - 1)` and `φ_c y = ∑_g θ_g • c g`.
    obtain ⟨θ, rfl⟩ :
        y ∈ LinearMap.range (Finsupp.linearCombination k (singleSub k G (1 : k))) := by
      rw [Finsupp.range_linearCombination, span_range_singleSub_one_eq_top]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, lift_linearCombination_singleSub] at hy
    rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply,
      cocycles₁LinearEquivAugmentationIdealHom_hom_linearCombination]
    exact hrel θ hy
  · rw [← cocycles₁LinearEquivAugmentationIdealHom_hom_linearCombination]
    exact h (by rw [LinearMap.mem_ker, lift_linearCombination_singleSub, hθ])

/-- *The values of a Ribet cocycle are killed by $`\ker u`.* If {lean}`c` is a Ribet cocycle
relative to $`g \mapsto u g - 1` and $`a \in k[G]` is killed by the algebra map of {lean}`u`, then
{lean}`a` kills every value {lean}`c g`. -/
theorem asAlgebraHom_apply_eq_zero_of_mem_ribetCocycles {T : Set G} {c : cocycles₁ (Rep.of ρ)}
    (hc : ⇑c ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) T) {a : MonoidAlgebra k G}
    (ha : a ∈ RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R)) (g : G) :
    ρ.asAlgebraHom a (c g) = 0 := by
  -- `a ([g] - 1)` lies in `I_G ∩ ker u`.
  have hmem : (augmentationIdeal k G).ρ.asAlgebraHom a (singleSub k G 1 g) ∈
      LinearMap.ker (AugmentationIdeal.lift k u) := by
    rw [mem_ker_lift_iff, ι_asAlgebraHom_singleSub, RingHom.mem_ker, map_mul,
      RingHom.mem_ker.mp ha, zero_mul]
  have h := (mem_ribetCocycles_iff_ker_lift_le c).mp (ribetCocycles_anti (Set.empty_subset T) hc)
    hmem
  -- `φ_c` is `k[G]`-linear, so it sends `a ([g] - 1)` to `a • c g`.
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.apply_asAlgebraHom] at h
  rwa [cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub, one_smul] at h

/-- *The coboundary of {lean}`v` is a Ribet cocycle exactly when $`I_G \cap \ker u` kills
{lean}`v`.* The coboundary $`g \mapsto \rho g v - v` is a Ribet cocycle relative to
$`g \mapsto u g - 1` exactly when every $`a \in k[G]` with coefficient sum $`0` that is killed by
the algebra map of {lean}`u` kills {lean}`v`. -/
theorem d₀₁_hom_mem_ribetCocycles_iff (v : V) :
    (d₀₁ (Rep.of ρ)).hom v ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅ ↔
      ∀ a ∈ RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
        RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R),
          ρ.asAlgebraHom a v = 0 := by
  -- The homomorphism of the coboundary of `v` is `y ↦ y • v`.
  have hφ (y : augmentationIdeal k G) : (cocycles₁LinearEquivAugmentationIdealHom (Rep.of ρ)
      (d₀₁ToCocycles₁ (Rep.of ρ) v)).hom y = ρ.asAlgebraHom ((augmentationι k G).hom y) v := by
    simpa only [Rep.of_ρ] using
      cocycles₁LinearEquivAugmentationIdealHom_hom_d₀₁ToCocycles₁ (A := Rep.of ρ) v y
  rw [← coe_d₀₁ToCocycles₁, mem_ribetCocycles_iff_ker_lift_le]
  refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨haI, haK⟩ := Submodule.mem_inf.mp ha
    -- An element of coefficient sum `0` comes from the augmentation ideal.
    obtain ⟨y, rfl⟩ := (exact_augmentationι_augmentation k G a).1
      (by rwa [augmentation_hom_apply, ← RingHom.mem_ker])
    rw [← hφ]
    exact h ((mem_ker_lift_iff u).mpr haK)
  · rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply, hφ]
    exact h _ (Submodule.mem_inf.mpr ⟨augmentationι_hom_mem_ker k G y, (mem_ker_lift_iff u).mp hy⟩)

/-- *The cocycle of a lift is Ribet exactly when the lift is killed by $`I_G \cap \ker u`.* Let
$`f : V \longrightarrow X` be an injective morphism of representations, $`y \in X`, and {lean}`c` a
one-cocycle of {name}`V` with $`f(c(g)) = g y - y` for all $`g`. Then {lean}`c` is a Ribet cocycle
relative to $`g \mapsto u g - 1` exactly when every $`a \in k[G]` with coefficient sum $`0` that is
killed by the algebra map of {lean}`u` kills {lean}`y`. -/
theorem mem_ribetCocycles_iff_of_comp_eq_d₀₁ {X : Rep.{u} k G} {f : Rep.of ρ ⟶ X}
    (hf : Function.Injective f.hom) {c : cocycles₁ (Rep.of ρ)} {y : X}
    (hc : f.hom ∘ ⇑c = (d₀₁ X).hom y) :
    ⇑c ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅ ↔
      ∀ a ∈ RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
        RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R),
          X.ρ.asAlgebraHom a y = 0 := by
  rw [← d₀₁_hom_mem_ribetCocycles_iff (ρ := X.ρ), ← coe_d₀₁ToCocycles₁,
    mem_ribetCocycles_iff_linearCombination_eq_zero,
    mem_ribetCocycles_iff_linearCombination_eq_zero]
  -- `f (∑_g θ_g • c g) = ∑_g θ_g • (g y - y)`, and `f` is injective.
  have hθ (θ : G →₀ k) : Finsupp.linearCombination k (d₀₁ToCocycles₁ X y) θ =
      f.hom (Finsupp.linearCombination k c θ) := by
    rw [coe_d₀₁ToCocycles₁, ← hc]
    exact (Finsupp.apply_linearCombination k f.hom.toLinearMap c θ).symm
  simp only [hθ, map_eq_zero_iff _ hf]

/-- *The Ribet cocycles of class $`0`.* A Ribet cocycle {lean}`c` relative to $`g \mapsto u g - 1`
has class $`0` in $`H^1(G, V)` exactly when it is the coboundary $`g \mapsto \rho g v - v` of an
element $`v` killed by every $`a \in k[G]` with coefficient sum $`0` that is killed by the algebra
map of {lean}`u`. -/
theorem H1π_eq_zero_iff_of_mem_ribetCocycles {c : cocycles₁ (Rep.of ρ)}
    (hc : ⇑c ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅) :
    H1π (Rep.of ρ) c = 0 ↔ ∃ v : V, (∀ a ∈ RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
      RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R), ρ.asAlgebraHom a v = 0) ∧
        (d₀₁ (Rep.of ρ)).hom v = ⇑c := by
  rw [H1π_eq_zero_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, (d₀₁_hom_mem_ribetCocycles_iff (u := u) v).mp (hv ▸ hc), hv⟩,
    fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩⟩

/-- *If {name}`ρ` kills $`\ker u`, every coboundary is a Ribet cocycle.* If every element of $`k[G]`
killed by the algebra map of {lean}`u` acts as $`0` on {name}`V`, then for every {lean}`v` the
coboundary $`g \mapsto \rho g v - v` is a Ribet cocycle relative to $`g \mapsto u g - 1`. -/
theorem d₀₁_hom_mem_ribetCocycles_of_ker_le
    (h : RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R) ≤
      RingHom.ker (ρ.asAlgebraHom : MonoidAlgebra k G →+* Module.End k V)) (v : V) :
    (d₀₁ (Rep.of ρ)).hom v ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅ :=
  (d₀₁_hom_mem_ribetCocycles_iff v).mpr fun _ ha ↦ by
    have h0 := RingHom.mem_ker.mp (h (Submodule.mem_inf.mp ha).2)
    rw [RingHom.coe_coe] at h0
    rw [h0, LinearMap.zero_apply]

end TauCeti
