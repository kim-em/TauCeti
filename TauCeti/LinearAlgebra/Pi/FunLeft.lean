/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Tuples in a submodule up to tuples constant on blocks

Let $`S` be a submodule of an $`R`-module $`M` and $`b : \iota \to \kappa` a map, whose fibres cut
$`\iota` into blocks. Precomposition with $`b` ({name}`LinearMap.funLeft` applied to $`R`, $`M` and
$`b`) sends $`u : \kappa \to M` to the tuple $`u \circ b`, which is constant on each block, and its
range consists exactly of these tuples. This file studies the submodule

{forward_lean}`Submodule.pi Set.univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)`

of $`\iota \to M`: the tuples that differ from a tuple with values in $`S` by a tuple constant on
each block. Within a block such a tuple is determined up to $`S`; across different blocks it is
unconstrained.

This is the linear algebra of additive characters of a torus that are smooth up to twists by
characters of the block determinants. Let $`T = (K^x)^n` be the diagonal torus of
$`\operatorname{GL}_n(K)` over a finite extension $`K` of $`\mathbb{Q}_p`, let $`H` be the space of
locally analytic additive characters $`K^x \to E`, with smooth subspace $`H_{\mathrm{sm}}`, and
identify the additive characters of $`T` with {forward_lean}`Fin n → H` through
$`\psi(t) = \sum_i \psi_i(t_i)`. For a standard Levi subgroup
$`\operatorname{GL}_{n_1} \times \cdots \times \operatorname{GL}_{n_r}` and its block map
$`b : \operatorname{Fin}(n) \to \operatorname{Fin}(r)`, the characters
$`\psi_{\mathrm{sm}} + \sum_j \psi_j \circ \det_j` with $`\psi_{\mathrm{sm}}` smooth (Ding,
Corollary 2.15 and (2.21)) are exactly the submodule above for $`M = H` and $`S = H_{\mathrm{sm}}`;
with a single block ({forward_lean}`κ = Unit`) these are the characters smooth up to a twist
$`\psi_0 \circ \det` (Ding, (2.17)). Since $`H_{\mathrm{sm}}` is a line and $`H` has dimension
$`1 + [K : \mathbb{Q}_p]`, the dimension formula below gives $`n + r [K : \mathbb{Q}_p]`.

## Main results

* {forward}`LinearMap.mem_range_funLeft_iff`: a tuple is of the form $`u \circ b` exactly when it
  factors through $`b`, that is, when it is constant on each block.
* {forward}`Submodule.mem_pi_sup_range_funLeft_iff`: a tuple $`v` lies in
  $`\operatorname{pi}(\operatorname{univ}, \lambda \_ \mapsto S) \sqcup \operatorname{range}(\operatorname{funLeft}(R, M, b))`
  exactly when $`v i - v j \in S` whenever $`b(i) = b(j)`.
* {forward}`Submodule.pi_univ_inf_range_funLeft`: the tuples with values in $`S` that are constant
  on each block are the tuples $`u \circ b` with $`u` taking values in $`S`.
* {forward}`Submodule.funLeft_mem_pi_sup_range_funLeft`: precomposition with $`f : \iota' \to \iota`
  carries the submodule attached to $`b` into the one attached to $`b \circ f`; in particular a
  permutation of $`\iota` preserving every block preserves the submodule.
* {forward}`Submodule.pi_sup_range_funLeft_comp_le`: coarsening the blocks along
  $`g : \kappa \to \kappa'` shrinks the submodule (equivalently, refining the blocks enlarges it);
  for instance the characters smooth up to a twist by $`\psi_0 \circ \det` are among those smooth up
  to twists by the block determinants.
* {forward}`Submodule.pi_sup_range_funLeft_inf_pi`: for $`S \le S'`, the members of the submodule
  with values in $`S'` are the tuples in $`S` up to tuples $`u \circ b` with $`u` taking values in
  $`S'`; for instance the characters smooth up to twists by the block determinants that are moreover
  locally $`\sigma`-analytic are those smooth up to twists by locally $`\sigma`-analytic block
  characters.
* {forward}`Submodule.finrank_pi_sup_map_funLeft`,
  {forward}`Submodule.finrank_pi_sup_range_funLeft`: for finite $`\iota`, $`\kappa`,
  finite-dimensional $`S'` over a division ring, surjective $`b` and $`S \le S'`, the dimension of
  the submodule of tuples in $`S` up to tuples $`u \circ b` with $`u` taking values in $`S'` is
  $`\operatorname{card} \iota \cdot \operatorname{finrank}(R, S) + \operatorname{card} \kappa \cdot (\operatorname{finrank}(R, S') - \operatorname{finrank}(R, S))`;
  for $`S' = \top` this is the dimension of the submodule above.

## References

* Y. Ding, _p-adic Hodge parameters in the crystabelline representations of $`\operatorname{GL}_n`_,
  Publ. Math. IHÉS 142 (2025), §2.3.1, (2.17), Corollary 2.15 and (2.21).
-/

public section

open Function Module Set

namespace LinearMap

variable (R : Type*) (M : Type*) {ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A tuple $`v : \iota \to M` is of the form $`u \circ b` exactly when it factors through
{lean}`b`, that is, when $`v(i) = v(j)` whenever $`b(i) = b(j)`. -/
theorem mem_range_funLeft_iff (b : ι → κ) {v : ι → M} :
    v ∈ range (funLeft R M b) ↔ v.FactorsThrough b := by
  rw [factorsThrough_iff, mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩

end LinearMap

namespace Submodule

variable {R M ι κ : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The tuples with values in {lean}`S` that are constant on the fibres of {lean}`b` are the tuples
$`u \circ b` with $`u` taking values in {lean}`S`. -/
theorem pi_univ_inf_range_funLeft (S : Submodule R M) (b : ι → κ) :
    pi univ (fun _ ↦ S) ⊓ LinearMap.range (LinearMap.funLeft R M b) =
      (pi univ fun _ ↦ S).map (LinearMap.funLeft R M b) := by
  classical
  apply le_antisymm
  · rintro _ ⟨hs, u, rfl⟩
    have hu : (u ∘ b).FactorsThrough b := fun _ _ h ↦ congrArg u h
    -- Replace `u` by a tuple agreeing with it on the range of `b` and vanishing elsewhere.
    refine ⟨extend b (u ∘ b) 0, fun k _ ↦ ?_, ?_⟩
    · by_cases h : ∃ a, b a = k
      · obtain ⟨a, rfl⟩ := h
        rw [hu.extend_apply]
        exact hs a trivial
      · rw [extend_apply' _ _ _ h]
        exact S.zero_mem
    · ext i
      exact hu.extend_apply (0 : κ → M) i
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨fun i _ ↦ hu (b i) trivial, LinearMap.mem_range_self _ _⟩

/-- Precomposition with $`f : \iota' \to \iota` carries the tuples that lie in {lean}`S` up to
tuples constant on the fibres of {lean}`b` to the tuples that lie in {lean}`S` up to tuples constant
on the fibres of $`b \circ f`. For a permutation {lean}`f` of {lean}`ι` with $`b \circ f = b`, this
says that permutations preserving every fibre of {lean}`b` preserve the submodule. -/
theorem funLeft_mem_pi_sup_range_funLeft {ι' : Type*} (S : Submodule R M) (b : ι → κ)
    (f : ι' → ι) {v : ι → M}
    (hv : v ∈ pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)) :
    LinearMap.funLeft R M f v ∈
      pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M (b ∘ f)) := by
  obtain ⟨s, hs, _, ⟨u, rfl⟩, rfl⟩ := mem_sup.mp hv
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.funLeft_comp]
  exact add_mem (mem_sup_left fun i _ ↦ hs (f i) trivial)
    (mem_sup_right (LinearMap.mem_range_self _ _))

/-- Coarsening the blocks shrinks the submodule (equivalently, refining them enlarges it): a tuple
constant on the fibres of $`g \circ b` up to {lean}`S` is constant on the fibres of {lean}`b` up to
{lean}`S`. -/
theorem pi_sup_range_funLeft_comp_le {κ' : Type*} (S : Submodule R M) (b : ι → κ) (g : κ → κ') :
    pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M (g ∘ b)) ≤
      pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b) := by
  rw [LinearMap.funLeft_comp]
  exact sup_le_sup_left (LinearMap.range_comp_le_range _ _) _

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

/-- A tuple $`v : \iota \to M` differs from a tuple with values in {lean}`S` by a tuple constant on
the fibres of {lean}`b` exactly when $`v i - v j \in S` whenever $`b(i) = b(j)`. -/
theorem mem_pi_sup_range_funLeft_iff (S : Submodule R M) (b : ι → κ) {v : ι → M} :
    v ∈ pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b) ↔
      ∀ i j, b i = b j → v i - v j ∈ S := by
  classical
  constructor
  · intro hv
    obtain ⟨s, hs, w, ⟨u, rfl⟩, rfl⟩ := mem_sup.mp hv
    intro i j hij
    simpa [LinearMap.funLeft_apply, hij] using S.sub_mem (hs i trivial) (hs j trivial)
  · intro hv
    -- Subtract the tuple `u ∘ b`, where `u` reads off `v` at a chosen point of each fibre.
    refine mem_sup.mpr ⟨v - LinearMap.funLeft R M b (extend b v 0), fun i _ ↦ ?_,
      LinearMap.funLeft R M b (extend b v 0), LinearMap.mem_range_self _ _, sub_add_cancel _ _⟩
    have h : ∃ a, b a = b i := ⟨i, rfl⟩
    obtain ⟨j, hj, hvj⟩ : ∃ j, b j = b i ∧ extend b v 0 (b i) = v j :=
      ⟨_, h.choose_spec, by rw [extend_def, dite_eq_left h]⟩
    rw [Pi.sub_apply, LinearMap.funLeft_apply, hvj]
    exact hv i j hj.symm

/-- For $`S \le S'`, the tuples with values in {lean}`S'` that lie in {lean}`S` up to tuples
constant on the fibres of {lean}`b` are those that lie in {lean}`S` up to tuples $`u \circ b` with
$`u` taking values in {lean}`S'`. -/
theorem pi_sup_range_funLeft_inf_pi {S S' : Submodule R M} (h : S ≤ S') (b : ι → κ) :
    (pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)) ⊓ pi univ (fun _ ↦ S') =
      pi univ (fun _ ↦ S) ⊔ (pi univ fun _ ↦ S').map (LinearMap.funLeft R M b) := by
  rw [sup_inf_assoc_of_le _ (pi_mono fun _ _ ↦ h), inf_comm, pi_univ_inf_range_funLeft]

end Ring

section DivisionRing

variable [DivisionRing R] [AddCommGroup M] [Module R M]

/-- For finite {lean}`ι` and {lean}`κ`, surjective {lean}`b` and $`S \le S'` with {lean}`S'`
finite-dimensional, the tuples in $`\iota \to M` that lie in {lean}`S` up to tuples $`u \circ b`
with $`u` taking values in {lean}`S'` form a submodule of dimension
$`\operatorname{card} \iota \cdot \operatorname{finrank}(R, S) + \operatorname{card} \kappa \cdot (\operatorname{finrank}(R, S') - \operatorname{finrank}(R, S))`.
-/
theorem finrank_pi_sup_map_funLeft [Fintype ι] [Fintype κ] {S S' : Submodule R M}
    [FiniteDimensional R S'] (h : S ≤ S') {b : ι → κ} (hb : Surjective b) :
    finrank R ↥(pi univ (fun _ ↦ S) ⊔ (pi univ fun _ ↦ S').map (LinearMap.funLeft R M b)) =
      Fintype.card ι * finrank R S + Fintype.card κ * (finrank R S' - finrank R S) := by
  have := finiteDimensional_of_le h
  have : FiniteDimensional R (pi univ fun _ : ι ↦ S) := .equiv (piEquiv _).symm
  have : FiniteDimensional R (pi univ fun _ : κ ↦ S') := .equiv (piEquiv _).symm
  have hinj := LinearMap.funLeft_injective_of_surjective R M b hb
  -- The two summands meet in the tuples `u ∘ b` with `u` taking values in `S`.
  have hinf : pi univ (fun _ ↦ S) ⊓ (pi univ fun _ ↦ S').map (LinearMap.funLeft R M b) =
      (pi univ fun _ ↦ S).map (LinearMap.funLeft R M b) := by
    refine le_antisymm ((inf_le_inf_left _ LinearMap.map_le_range).trans
      (pi_univ_inf_range_funLeft S b).le) (le_inf
        ((pi_univ_inf_range_funLeft S b).ge.trans inf_le_left) (map_mono (pi_mono fun _ _ ↦ h)))
  have h' := finrank_sup_add_finrank_inf_eq (pi univ fun _ ↦ S)
    ((pi univ fun _ ↦ S').map (LinearMap.funLeft R M b))
  rw [hinf, ← (equivMapOfInjective _ hinj _).finrank_eq,
    ← (equivMapOfInjective _ hinj _).finrank_eq, finrank_pi_univ, finrank_pi_univ,
    finrank_pi_univ] at h'
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h'
  have hS : Fintype.card κ * finrank R S ≤ Fintype.card κ * finrank R S' :=
    Nat.mul_le_mul_left _ (finrank_mono h)
  rw [Nat.mul_sub]
  omega

/-- For finite {lean}`ι` and {lean}`κ`, finite-dimensional {lean}`M` and surjective {lean}`b`, the
tuples in $`\iota \to M` that lie in {lean}`S` up to tuples constant on the fibres of {lean}`b` form
a submodule of dimension
$`\operatorname{card} \iota \cdot \operatorname{finrank}(R, S) + \operatorname{card} \kappa \cdot (\operatorname{finrank}(R, M) - \operatorname{finrank}(R, S))`.
-/
theorem finrank_pi_sup_range_funLeft [Fintype ι] [Fintype κ] [FiniteDimensional R M]
    (S : Submodule R M) {b : ι → κ} (hb : Surjective b) :
    finrank R ↥(pi univ (fun _ ↦ S) ⊔ LinearMap.range (LinearMap.funLeft R M b)) =
      Fintype.card ι * finrank R S + Fintype.card κ * (finrank R M - finrank R S) := by
  rw [LinearMap.range_eq_map, ← pi_top univ, finrank_pi_sup_map_funLeft le_top hb, finrank_top]

end DivisionRing

end Submodule
