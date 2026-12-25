/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness, total-multiplicity bounds, and jump multisets for Hodge–Tate maps

Building on {module}`TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish the
finite-dimensional jump theory for Hodge–Tate weight spaces
$`\operatorname{hodgeTateMaps}(j, \rho, \gamma, u)`. When
$`\operatorname{range}(j) \in \mathcal{N}(1)` and the space of $`\gamma`-semilinear maps from $`T`
to $`\mathbb{C}_p` is finite-dimensional over $`\mathbb{C}_p`, choosing a {name}`PadicAlgCl` of
$`p`-basis of each weight space and applying
{name (full := PadicComplex.linearIndependent_sigma_of_hodgeTateMaps)}`linearIndependent_sigma_of_hodgeTateMaps`
yields a single finite $`\mathbb{C}_p`-linearly independent family across all weights, from which
weightwise finiteness, the total-multiplicity bound, and finite support all follow:

* {forward}`PadicComplex.finite_hodgeTateMaps`: each weight space
  $`\operatorname{hodgeTateMaps}(j, \rho, \gamma, u)` is finite-dimensional over {name}`PadicAlgCl`
  of $`p` (so nonzero $`\operatorname{hodgeTateJump}(j, \rho, \gamma, u)` detects every nontrivial
  weight space via
  {name (full := PadicComplex.hodgeTateJump_eq_zero_iff)}`hodgeTateJump_eq_zero_iff`).
* {forward}`PadicComplex.sum_hodgeTateJump_le_finrank`: for any finite set of weights
  $`s \subseteq \mathbb{Z}`, $`\sum_{u \in s} \operatorname{hodgeTateJump}(j, \rho, \gamma, u)` is
  at most the $`\mathbb{C}_p`-dimension of the space of $`\gamma`-semilinear maps from $`T` to
  $`\mathbb{C}_p`.
* {forward}`PadicComplex.finite_support_hodgeTateJump`: only finitely many weights $`u : \mathbb{Z}`
  have nonzero $`\operatorname{hodgeTateJump}(j, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateJump_eq_zero_of_span_range_eq_top`: when
  $`\operatorname{hodgeTateMaps}(j, \rho_L, \gamma_0, k)` is finite-dimensional over
  {name}`PadicAlgCl` of $`p`, vanishing of $`\operatorname{hodgeTateJump}(j, \rho_L, \gamma_0, k)`
  forces vanishing of $`\operatorname{hodgeTateJump}(j, \rho, \gamma, k)` for every compatible
  $`\gamma` when the images of eventually equivariant semilinear maps from $`L` span $`V` over $`K`.
* {forward}`PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero`: when
  $`\operatorname{range}(j) \in \mathcal{N}(1)`, uniform finiteness of the union of Hodge–Tate jump
  supports across all $`O`-algebra homomorphisms $`\gamma` from $`K` to $`\mathbb{C}_p` when the
  images of eventually equivariant semilinear maps from a source $`L` (whose space of
  $`\operatorname{algebraMap}(O, \mathbb{C}_p)`-semilinear maps $`L \to \mathbb{C}_p` is
  finite-dimensional over $`\mathbb{C}_p`) span $`V` over $`K`.
* {forward}`PadicComplex.exists_bound_of_hodgeTateJump_ne_zero`: all weights with nonzero jump lie
  in $`[-a, a]` for some $`a : \mathbb{N}`.
* {forward}`PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero_family_of_finite`: finiteness of
  the combined Hodge–Tate jump support across $`O`-algebra homomorphisms $`\gamma` from $`R` to
  $`\mathbb{C}_p` of a family $`\rho \eta i` when the index types $`I` and $`\iota \eta` are finite
  and each $`\rho \eta i` has finite jump support across $`O`-algebra homomorphisms $`\gamma` from
  $`R` to $`\mathbb{C}_p`.
* {forward}`PadicComplex.finite_setOf_exists_hodgeTateJump_ne_zero_family_of_hasHodgeTateJumps`:
  finiteness of the combined Hodge–Tate jump support across $`O`-algebra homomorphisms $`\gamma`
  from $`R` to $`\mathbb{C}_p` of a family $`\rho \eta i` whose Hodge–Tate jump multisets all belong
  to a family $`J : \tau \to \operatorname{Multiset}(\mathbb{Z})` indexed by a finite type $`\tau`.
* {forward}`PadicComplex.exists_common_bound_of_hodgeTateJump_ne_zero`: common bound
  $`d : \mathbb{N}` on {name}`Int.natAbs` of $`k` across a representation $`r` and a family
  $`\rho \eta i` whose Hodge–Tate jump supports across $`O`-algebra homomorphisms $`\gamma` from
  $`R` to $`\mathbb{C}_p` are finite.
* {forward}`PadicComplex.exists_hasHodgeTateJumps`: existence of the Hodge–Tate jump multiset (which
  records every nontrivial weight space once
  {forward (full := PadicComplex.finite_hodgeTateMaps)}`finite_hodgeTateMaps` holds).

## Provenance

Adapted and generalized from [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright
2026 Anthropic, PBC), files [src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean][HodgeTateForms]
(the source's finiteness theorem for Hodge–Tate maps),
[src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean][HodgeTateJumps] (the source's jump-bound
theorem), and [src/Lib/PadicHodge/Limit/TraceLimit.lean][TraceLimit] at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (the source's finiteness theorem for
nonzero jumps, the source's finiteness theorem for nonzero approximate jumps of trace limits).

[HodgeTateForms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean
[HodgeTateJumps]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean
[TraceLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
  {γ : R →+* ℂ_[p]}

private theorem linearIndependent_ofVectorSpace_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) :
    LinearIndependent ℂ_[p]
      (fun x : Σ u : ℤ, Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u) ↦
        (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ x.fst) x.snd).val) :=
  linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) ↦
      (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u) i).val)
    (fun u i ↦ (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u) i).property)
    (fun u ↦ (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)).linearIndependent.map'
      (hodgeTateMaps j ρ γ u).subtype (Submodule.ker_subtype _))

/-- If {lean}`Set.range j ∈ 𝓝 1` and {lean}`T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, then each Hodge–Tate weight space {lean}`hodgeTateMaps j ρ γ u` is
finite-dimensional over {lean}`PadicAlgCl p`. -/
theorem finite_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])]
    (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := by
  let ι (v : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ v)
  have : Finite (Σ v : ℤ, ι v) :=
    (linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).finite
  have : Finite (ι u) := Finite.of_injective _ (sigma_mk_injective (β := fun v ↦ ↥(ι v)) (i := u))
  exact Module.Finite.of_basis (Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u))

/-- If {lean}`Set.range j ∈ 𝓝 1` and {lean}`T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, then the sum of Hodge–Tate jump multiplicities over any finite set of weights
{lean}`s : Finset ℤ` is at most {lean}`Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`. -/
theorem sum_hodgeTateJump_le_finrank (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] (s : Finset ℤ) :
    ∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := by
  let b (u : ℤ) := Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) :=
    finite_hodgeTateMaps hj u
  have (u : ℤ) : Finite (ι u) := Module.Finite.finite_basis (b u)
  let _ (u : ℤ) : Fintype (ι u) := Fintype.ofFinite (ι u)
  let e : (Σ u : s, ι u.val) → Σ u : ℤ, ι u := Sigma.map Subtype.val fun _ ↦ id
  have he : Function.Injective e :=
    Function.Injective.sigma_map Subtype.val_injective fun _ ↦ Function.injective_id
  have hcard :=
    ((linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).comp e
      he).fintype_card_le_finrank
  rw [Fintype.card_sigma, Finset.sum_coe_sort s (fun u ↦ Fintype.card (ι u))] at hcard
  simpa [hodgeTateJump_def, Module.finrank_eq_card_basis (b _)] using hcard

/-- If {lean}`Set.range j ∈ 𝓝 1` and {lean}`T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, then only finitely many weights $`u : \mathbb{Z}` have nonzero
$`\operatorname{hodgeTateJump}(j, \rho, \gamma, u)`. -/
theorem finite_support_hodgeTateJump (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    (Function.support (hodgeTateJump j ρ γ)).Finite := by
  let b (u : ℤ) := Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have : Finite (Σ u : ℤ, ι u) :=
    (linearIndependent_ofVectorSpace_hodgeTateMaps (ρ := ρ) (γ := γ) hj).finite
  refine (Set.finite_range (Sigma.fst : (Σ u : ℤ, ι u) → ℤ)).subset fun u hu ↦ ?_
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := finite_hodgeTateMaps hj u
  have : Finite (ι u) := Module.Finite.finite_basis (b u)
  have : Fintype (ι u) := Fintype.ofFinite (ι u)
  have hpos : 0 < Fintype.card (ι u) := by
    rw [← Module.finrank_eq_card_basis (b u), ← hodgeTateJump_def]
    exact Nat.pos_of_ne_zero (Function.mem_support.mp hu)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨⟨u, i⟩, rfl⟩

section UniformJumpBounds

variable {O K L V : Type*} [CommSemiring O] [CommSemiring K]
  [AddCommMonoid L] [Module O L] [AddCommMonoid V] [Module K V]

/-- If {lean}`hodgeTateMaps j ρL γ₀ k` is finite-dimensional over {lean}`PadicAlgCl p`,
{lean}`γ : K →+* ℂ_[p]` is compatible with {lean}`γ₀ : O →+* ℂ_[p]` via {lean}`φ : O →+* K`, and the
ranges of eventually equivariant {lean}`φ`-semilinear maps from {lean}`L` span {lean}`V` over
{lean}`K`, then {lean}`hodgeTateJump j ρL γ₀ k = 0` forces {lean}`hodgeTateJump j ρ γ k = 0`. -/
theorem hodgeTateJump_eq_zero_of_span_range_eq_top {φ : O →+* K} {γ₀ : O →+* ℂ_[p]}
    {γ : K →+* ℂ_[p]} [RingHomCompTriple φ γ γ₀] {ρL : Representation O Γ L}
    {ρ : Representation K Γ V} {k : ℤ} [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL γ₀ k)]
    (hspan : Submodule.span K
      (⋃ (u : L →ₛₗ[φ] V) (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
        Set.range u) = ⊤)
    (hk : hodgeTateJump j ρL γ₀ k = 0) : hodgeTateJump j ρ γ k = 0 := by
  have hbotL : hodgeTateMaps j ρL γ₀ k = ⊥ := (hodgeTateJump_eq_zero_iff k).mp hk
  have hbotV : hodgeTateMaps j ρ γ k = ⊥ := eq_bot_iff.mpr fun f hf ↦ by
    have hker : Submodule.span K
        (⋃ (u : L →ₛₗ[φ] V) (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
          Set.range u) ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro v hv
      simp only [Set.mem_iUnion, Set.mem_range] at hv
      obtain ⟨u, hu_eq, y, rfl⟩ := hv
      exact (hodgeTateMaps.pull_eq_zero_iff k u hu_eq ⟨f, hf⟩).mp
        (Subtype.ext <| by simpa [hbotL] using (hodgeTateMaps.pull k u hu_eq ⟨f, hf⟩).property) y
    rw [hspan, top_le_iff] at hker
    exact LinearMap.ker_eq_top.mp hker
  rw [hodgeTateJump_def, hbotV, finrank_bot]

/-- If {lean}`Set.range j ∈ 𝓝 1`, {lean}`L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, and the ranges of eventually equivariant {lean}`algebraMap O K`-semilinear maps
from {lean}`L` span {lean}`V` over {lean}`K`, then the union of the Hodge–Tate jump supports of
{lean}`ρ` across all $`O`-algebra homomorphisms $`\gamma` from $`K` to $`\mathbb{C}_p` is finite. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero [Algebra O K] [Algebra O ℂ_[p]]
    {ρL : Representation O Γ L} {ρ : Representation K Γ V} (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p])]
    (hspan : Submodule.span K
      (⋃ (u : L →ₛₗ[algebraMap O K] V)
        (_ : ∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)),
        Set.range u) = ⊤) :
    {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j ρ γ.toRingHom k ≠ 0}.Finite := by
  refine (finite_support_hodgeTateJump (ρ := ρL) (γ := algebraMap O ℂ_[p]) hj).subset ?_
  rintro k ⟨γ, hk⟩
  have : RingHomCompTriple (algebraMap O K) γ.toRingHom (algebraMap O ℂ_[p]) :=
    ⟨γ.comp_algebraMap_of_tower O⟩
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL (algebraMap O ℂ_[p]) k) :=
    finite_hodgeTateMaps hj k
  exact fun h0 ↦ hk (hodgeTateJump_eq_zero_of_span_range_eq_top hspan h0)

end UniformJumpBounds

/-- If {lean}`Set.range j ∈ 𝓝 1` and {lean}`T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, then all weights $`u : \mathbb{Z}` with nonzero
$`\operatorname{hodgeTateJump}(j, \rho, \gamma, u)` lie in $`[-a, a]` for some $`a : \mathbb{N}`. -/
theorem exists_bound_of_hodgeTateJump_ne_zero (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ a : ℕ, ∀ u : ℤ, hodgeTateJump j ρ γ u ≠ 0 → -(a : ℤ) ≤ u ∧ u ≤ (a : ℤ) := by
  classical
  have hfin := finite_support_hodgeTateJump (ρ := ρ) (γ := γ) hj
  refine ⟨hfin.toFinset.sup Int.natAbs, fun u hu ↦ ?_⟩
  have hle : u.natAbs ≤ hfin.toFinset.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr (Function.mem_support.mpr hu))
  omega

/-- The union of the Hodge–Tate jump supports of a family $`\rho \eta i` across all $`\eta`, $`i`,
and $`O`-algebra homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p` is finite when the index types
{lean}`I` and $`\iota \eta` are finite and each $`\rho \eta i` has finite jump support across
$`O`-algebra homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p`. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero_family_of_finite {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]]
    [Finite I] [∀ η, Finite (ι η)]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (hfin : ∀ η i,
      {k : ℤ | ∃ γ : R →ₐ[O] ℂ_[p], hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun η ↦ Set.finite_iUnion fun i ↦ hfin η i).subset ?_
  rintro k ⟨η, i, γ, hk⟩
  exact Set.mem_iUnion₂.mpr ⟨η, i, γ, hk⟩

/-- The union of the Hodge–Tate jump supports of a family $`\rho \eta i` across all $`\eta`, $`i`,
and $`O`-algebra homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p` is finite when there is a
finite label type {lean}`τ` and a family of multisets {lean}`J : τ → Multiset ℤ` such that every
$`\rho \eta i` at every $`O`-algebra homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p` has jumps
$`J(t)` for some $`t : \tau`. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero_family_of_hasHodgeTateJumps
    {O I τ : Type*} {ι : I → Type*} {W : (η : I) → ι η → Type*}
    [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]] [Finite τ]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (J : τ → Multiset ℤ)
    (hJ : ∀ η i (γ : R →ₐ[O] ℂ_[p]),
      ∃ t : τ, HasHodgeTateJumps j (ρ η i) γ.toRingHom (J t)) :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun t : τ ↦ (J t).finite_toSet).subset ?_
  rintro k ⟨η, i, γ, hk⟩
  obtain ⟨t, ht⟩ := hJ η i γ
  rw [hasHodgeTateJumps_iff] at ht
  exact Set.mem_iUnion.mpr ⟨t, Multiset.count_ne_zero.mp ((ht k).symm.trans_ne hk)⟩

/-- If {lean}`r` has finitely many Hodge–Tate jumps across {lean}`R →ₐ[O] ℂ_[p]` and a family
$`\rho \eta i` has finite combined Hodge–Tate jump support across $`\eta`, $`i`, and $`O`-algebra
homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p`, then there is a common bound $`d : \mathbb{N}`
on {name}`Int.natAbs` of $`k` for all jumps of {lean}`r` and all $`\rho \eta i` across $`O`-algebra
homomorphisms $`\gamma` from $`R` to $`\mathbb{C}_p`. -/
theorem exists_common_bound_of_hodgeTateJump_ne_zero {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O R] [Algebra O ℂ_[p]]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module R (W η i)]
    {r : Representation R Γ T} {ρ : (η : I) → (i : ι η) → Representation R Γ (W η i)}
    (hr : {k : ℤ | ∃ γ : R →ₐ[O] ℂ_[p], hodgeTateJump j r γ.toRingHom k ≠ 0}.Finite)
    (hfam : {k : ℤ | ∃ (η : I) (i : ι η) (γ : R →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) :
    ∃ d : ℕ, (∀ (γ : R →ₐ[O] ℂ_[p]) (k : ℤ), hodgeTateJump j r γ.toRingHom k ≠ 0 → k.natAbs ≤ d) ∧
      (∀ η i (γ : R →ₐ[O] ℂ_[p]) (k : ℤ),
        hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0 → k.natAbs ≤ d) := by
  obtain ⟨d, hd⟩ := ((hr.union hfam).image Int.natAbs).bddAbove
  exact ⟨d, fun γ k hk ↦ hd ⟨k, Or.inl ⟨γ, hk⟩, rfl⟩,
    fun η i γ k hk ↦ hd ⟨k, Or.inr ⟨η, i, γ, hk⟩, rfl⟩⟩

/-- Whenever {lean}`Set.range j ∈ 𝓝 1` and {lean}`T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over
$`\mathbb{C}_p`, there exists a multiset $`J : \operatorname{Multiset}(\mathbb{Z})` of Hodge–Tate
jumps ($`\operatorname{HasHodgeTateJumps}(j, \rho, \gamma, J)`). -/
theorem exists_hasHodgeTateJumps (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J :=
  exists_hasHodgeTateJumps_iff.mpr (finite_support_hodgeTateJump hj)

end PadicComplex
