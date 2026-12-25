/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge–Tate jumps of subobjects of products

If the range of $`j` is a neighborhood of $`1` and eventually equivariant maps $`f(i)` from $`\rho`
into a family $`\tau i` (whose semilinear forms are spanned over $`\mathbb{C}_p` by Hodge–Tate maps)
are jointly injective — or, more generally, pullbacks of Hodge–Tate families on $`S(i)` span the
space of $`\gamma'`-semilinear maps from $`T'` to $`\mathbb{C}_p` — then every weight $`u` with
nontrivial {name}`PadicComplex.hodgeTateMaps` on $`\rho` (and, under weightwise
finite-dimensionality, every Hodge–Tate jump of $`\rho`) already occurs for some $`\tau i` (jump
containment for subobjects):

* {forward}`PadicComplex.hodgeTateMaps_eq_bot_of_span_pullback`,
  {forward (full := PadicComplex.exists_hodgeTateJump_ne_zero_of_span_pullback)}`exists_hodgeTateJump_ne_zero_of_span_pullback`:
  vanishing and jump containment when pullbacks of Hodge–Tate families on $`S(i)` span the space of
  $`\gamma'`-semilinear maps from $`T'` to $`\mathbb{C}_p`.
* {forward}`PadicComplex.hodgeTateMaps_eq_bot_of_linearIndependent`,
  {forward (full := PadicComplex.exists_hodgeTateJump_ne_zero_of_linearIndependent)}`exists_hodgeTateJump_ne_zero_of_linearIndependent`:
  coordinate linear-independence criterion.
* {forward}`PadicComplex.hodgeTateMaps_eq_bot_of_jointly_injective`,
  {forward (full := PadicComplex.exists_hodgeTateJump_ne_zero_of_jointly_injective)}`exists_hodgeTateJump_ne_zero_of_jointly_injective`:
  specialization to jointly injective eventually equivariant $`R`-linear maps $`f(i)`, $`R`-linear
  from $`T` to $`S(i)`, over injective $`\gamma`.

## References
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994); O. Brinon
  and B. Conrad, _CMI summer school notes on $`p`-adic Hodge theory_ (2009), §2.
* Adapted from the source's span-pullback lemma, the source's linear-independence jump lemma, and
  the source's jointly-injective jump lemma in [HodgeTateJumps.lean][HodgeTateJumps] of grh-lean
  ([https://github.com/lsernau/grh-lean][grhlean], commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC).

[HodgeTateJumps]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean
[grhlean]: https://github.com/lsernau/grh-lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
open Topology Filter Module
namespace PadicComplex
variable {p : ℕ} [Fact p.Prime]

section SpanPullback
variable {Γ R' T' ι : Type*} [Monoid Γ] [CommSemiring R'] [AddCommMonoid T'] [Module R' T']
  {R S m : ι → Type*} [∀ i, CommSemiring (R i)] [∀ i, AddCommMonoid (S i)]
  [∀ i, Module (R i) (S i)]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {σ : Representation R' Γ T'} {γ' : R' →+* ℂ_[p]}
  {τ : ∀ i, Representation (R i) Γ (S i)} {φ : ∀ i, R' →+* R i} {δ : ∀ i, R i →+* ℂ_[p]}

private theorem exists_hodgeTateJump_ne_zero_of_forall_eq_bot {u : ℤ}
    [∀ i, Module.Finite (PadicAlgCl p) (hodgeTateMaps j (τ i) (δ i) u)]
    (hbot : (∀ i, hodgeTateMaps j (τ i) (δ i) u = ⊥) → hodgeTateMaps j σ γ' u = ⊥)
    (hne : hodgeTateJump j σ γ' u ≠ 0) : ∃ i, hodgeTateJump j (τ i) (δ i) u ≠ 0 := by
  by_contra! hzero
  have h0 := hbot fun i ↦ (hodgeTateJump_eq_zero_iff u).mp (hzero i)
  exact hodgeTateMaps_ne_bot_of_hodgeTateJump_ne_zero hne h0

variable [∀ i, RingHomCompTriple (φ i) (δ i) γ']
  (f : ∀ i, T' →ₛₗ[φ i] S i) (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (σ g x) = τ i g (f i x))
  {k : ∀ i, m i → ℤ} {b : ∀ i, m i → (S i →ₛₗ[δ i] ℂ_[p])}
  (hb : ∀ i y, b i y ∈ hodgeTateMaps j (τ i) (δ i) (k i y))

include hf hb in
/-- If {lean}`Set.range j ∈ 𝓝 1` and pullbacks of Hodge–Tate families $`b(i)` along eventually
equivariant $`f(i)` span {lean}`T' →ₛₗ[γ'] ℂ_[p]`, then
{lean}`∀ i, hodgeTateMaps j (τ i) (δ i) u = ⊥` implies {lean}`hodgeTateMaps j σ γ' u = ⊥`. -/
theorem hodgeTateMaps_eq_bot_of_span_pullback (hj : Set.range j ∈ 𝓝 1)
    (hspan : ⊤ ≤ Submodule.span ℂ_[p] (Set.range fun y : Σ i, m i ↦ (b y.1 y.2).comp (f y.1)))
    {u : ℤ} (hzero : ∀ i, hodgeTateMaps j (τ i) (δ i) u = ⊥) : hodgeTateMaps j σ γ' u = ⊥ := by
  refine eq_bot_iff.mpr fun F hF ↦ ?_
  have hweight (y : Σ i, m i) : (b y.1 y.2).comp (f y.1) ∈ hodgeTateMaps j σ γ' (k y.1 y.2) := by
    rw [← hodgeTateMaps.pull_apply (k y.1 y.2) (f y.1) (hf y.1) ⟨b y.1 y.2, hb y.1 y.2⟩]
    exact (hodgeTateMaps.pull (k y.1 y.2) (f y.1) (hf y.1) ⟨b y.1 y.2, hb y.1 y.2⟩).property
  have hmem := mem_span_image_of_mem_hodgeTateMaps hj hweight hF (hspan Submodule.mem_top)
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨⟨i, y⟩, hy, rfl⟩
  have hby : b i y = 0 := by rw [← Submodule.mem_bot (PadicAlgCl p), ← hzero i, ← hy]; exact hb i y
  simp [hby]
include hf hb in
/-- Jump-level version of {name}`hodgeTateMaps_eq_bot_of_span_pullback` when each weight-{lean}`u`
space $`\operatorname{hodgeTateMaps}(j, \tau(i), \delta(i), u)` is finite-dimensional over
{lean}`PadicAlgCl p`. -/
theorem exists_hodgeTateJump_ne_zero_of_span_pullback (hj : Set.range j ∈ 𝓝 1)
    (hspan : ⊤ ≤ Submodule.span ℂ_[p] (Set.range fun y : Σ i, m i ↦ (b y.1 y.2).comp (f y.1)))
    {u : ℤ} [∀ i, Module.Finite (PadicAlgCl p) (hodgeTateMaps j (τ i) (δ i) u)]
    (hne : hodgeTateJump j σ γ' u ≠ 0) : ∃ i, hodgeTateJump j (τ i) (δ i) u ≠ 0 :=
  exists_hodgeTateJump_ne_zero_of_forall_eq_bot
    (hodgeTateMaps_eq_bot_of_span_pullback f hf hb hj hspan) hne

section LinearIndependent
variable {κ : Type*} [Finite κ] {n : ι → Type*} (e : Basis κ R' T')
  (c : ∀ i, Basis (n i) (R i) (S i))
  (hindep : LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i, n i) ↦
    δ l.1 ((c l.1).repr (f l.1 (e a)) l.2))
  (hb_span : ∀ i, ⊤ ≤ Submodule.span ℂ_[p] (Set.range (b i)))

include hf hb hindep hb_span in
/-- If {lean}`Set.range j ∈ 𝓝 1`, $`f(i)` are eventually equivariant, {lean}`e` is a finite basis of
{lean}`T'`, the $`\delta i`-images of coordinates of $`f(i)(e(a))` in bases $`c(i)` are
$`\mathbb{C}_p`-linearly independent, and each space of $`\delta(i)`-semilinear maps from $`S(i)` to
$`\mathbb{C}_p` is spanned by Hodge–Tate maps $`b(i)`, then vanishing of
$`\operatorname{hodgeTateMaps}(j, \tau(i), \delta(i), u)` for all $`i` implies
{lean}`hodgeTateMaps j σ γ' u = ⊥`. -/
theorem hodgeTateMaps_eq_bot_of_linearIndependent (hj : Set.range j ∈ 𝓝 1)
    {u : ℤ} (hzero : ∀ i, hodgeTateMaps j (τ i) (δ i) u = ⊥) : hodgeTateMaps j σ γ' u = ⊥ := by
  have := Fintype.ofFinite κ
  refine hodgeTateMaps_eq_bot_of_span_pullback f hf hb hj ?_ hzero
  set W : Submodule ℂ_[p] (T' →ₛₗ[γ'] ℂ_[p]) :=
    Submodule.span ℂ_[p] (Set.range fun y : Σ i, m i ↦ (b y.1 y.2).comp (f y.1))
  have hpull (i : ι) (F : S i →ₛₗ[δ i] ℂ_[p]) : F.comp (f i) ∈ W := by
    have hmem := Submodule.mem_map_of_mem (f := LinearMap.lcompₛₗ ℂ_[p] ℂ_[p] (δ i) (f i))
      (hb_span i (Submodule.mem_top (x := F)))
    rw [Submodule.map_span] at hmem
    exact Submodule.span_mono (by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨⟨i, y⟩, rfl⟩) hmem
  have htop : ⊤ ≤ W.map (e.semilinearMapEquivFun ℂ_[p] γ').toLinearMap := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 hindep, Submodule.span_le, Set.range_subset_iff]
    rintro ⟨i, l⟩
    exact ⟨_, hpull i ((δ i).toSemilinearMap.comp ((c i).coord l)),
      funext fun a ↦ by simp [Basis.semilinearMapEquivFun_apply, flip]⟩
  exact (Submodule.map_le_map_iff_of_injective
    (e.semilinearMapEquivFun ℂ_[p] γ').injective ⊤ W).1 (le_top.trans htop)
include hf hb hindep hb_span in
/-- Jump-level version of {name}`hodgeTateMaps_eq_bot_of_linearIndependent` when each
weight-{lean}`u` space $`\operatorname{hodgeTateMaps}(j, \tau(i), \delta(i), u)` is
finite-dimensional over {lean}`PadicAlgCl p`. -/
theorem exists_hodgeTateJump_ne_zero_of_linearIndependent (hj : Set.range j ∈ 𝓝 1)
    {u : ℤ} [∀ i, Module.Finite (PadicAlgCl p) (hodgeTateMaps j (τ i) (δ i) u)]
    (hne : hodgeTateJump j σ γ' u ≠ 0) : ∃ i, hodgeTateJump j (τ i) (δ i) u ≠ 0 :=
  exists_hodgeTateJump_ne_zero_of_forall_eq_bot
    (hodgeTateMaps_eq_bot_of_linearIndependent f hf hb e c hindep hb_span hj) hne
end LinearIndependent
end SpanPullback

section JointlyInjective
variable {Γ R T ι κ : Type*} [Monoid Γ] [CommRing R] [AddCommGroup T] [Module R T]
  {S m n : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}
  {τ : ∀ i, Representation R Γ (S i)} [Finite ι] [Finite κ] [∀ i, Finite (n i)]
  (e : Basis κ R T) (c : ∀ i, Basis (n i) R (S i)) (f : ∀ i, T →ₗ[R] S i)
  (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (ρ g x) = τ i g (f i x))
  (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0) {k : ∀ i, m i → ℤ}
  {b : ∀ i, m i → (S i →ₛₗ[γ] ℂ_[p])} (hb : ∀ i y, b i y ∈ hodgeTateMaps j (τ i) γ (k i y))
  (hb_span : ∀ i, ⊤ ≤ Submodule.span ℂ_[p] (Set.range (b i)))

include e c hf hinj hb hb_span in
/-- If {lean}`Set.range j ∈ 𝓝 1`, $`f(i)`, $`R`-linear from $`T` to $`S(i)`, are jointly injective
eventually equivariant maps over injective {lean}`γ`, {lean}`T` and each $`S(i)` have finite
{lean}`R`-bases ({lean}`ι` finite), and each space of $`\gamma`-semilinear maps from $`S(i)` to
$`\mathbb{C}_p` is spanned by Hodge–Tate maps, then {lean}`∀ i, hodgeTateMaps j (τ i) γ u = ⊥`
implies {lean}`hodgeTateMaps j ρ γ u = ⊥`. -/
theorem hodgeTateMaps_eq_bot_of_jointly_injective (hj : Set.range j ∈ 𝓝 1)
    (hγ : Function.Injective γ) {u : ℤ} (hzero : ∀ i, hodgeTateMaps j (τ i) γ u = ⊥) :
    hodgeTateMaps j ρ γ u = ⊥ := by
  let _ : Algebra R ℂ_[p] := γ.toAlgebra
  have : FaithfulSMul R ℂ_[p] := (faithfulSMul_iff_algebraMap_injective R ℂ_[p]).2 hγ
  let coords : T →ₗ[R] (Σ i, n i) → R := LinearMap.pi fun l ↦ (c l.1).coord l.2 ∘ₗ f l.1
  have hker : LinearMap.ker coords = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun x hx ↦ hinj x fun i ↦ (c i).ext_elem fun l ↦ by
      simpa [coords] using congrFun hx ⟨i, l⟩
  have hindep : LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i, n i) ↦
      algebraMap R ℂ_[p] ((c l.1).repr (f l.1 (e a)) l.2) :=
    linearIndependent_algebraMap_comp_iff.2 (e.linearIndependent.map' coords hker)
  exact hodgeTateMaps_eq_bot_of_linearIndependent f hf hb e c
    (by simpa only [RingHom.algebraMap_toAlgebra] using hindep) hb_span hj hzero

include e c hf hinj hb hb_span in
/-- If {lean}`Set.range j ∈ 𝓝 1`, every Hodge–Tate jump of a finite-rank free representation
{lean}`T` admitting jointly injective eventually equivariant {lean}`R`-linear maps $`f(i)`,
$`R`-linear from $`T` to $`S(i)`, (with {lean}`γ` injective, {lean}`ι` finite, and each $`S(i)`
finite-rank free with space of $`\gamma`-semilinear maps from $`S(i)` to $`\mathbb{C}_p` spanned by
Hodge–Tate maps) is a jump of some $`S(i)`. -/
theorem exists_hodgeTateJump_ne_zero_of_jointly_injective (hj : Set.range j ∈ 𝓝 1)
    (hγ : Function.Injective γ) {u : ℤ} (hne : hodgeTateJump j ρ γ u ≠ 0) :
    ∃ i, hodgeTateJump j (τ i) γ u ≠ 0 := by
  have (i : ι) : Module.Finite ℂ_[p] (S i →ₛₗ[γ] ℂ_[p]) :=
    Module.Finite.equiv ((c i).semilinearMapEquivFun ℂ_[p] γ).symm
  have (i : ι) := finite_hodgeTateMaps (j := j) (ρ := τ i) (γ := γ) hj u
  exact exists_hodgeTateJump_ne_zero_of_forall_eq_bot
    (hodgeTateMaps_eq_bot_of_jointly_injective e c f hf hinj hb hb_span hj hγ) hne
end JointlyInjective
end PadicComplex
