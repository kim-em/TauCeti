/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.Comap
public import TauCeti.Probability.FreeProbability.Cumulant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Free cumulants with products as arguments

Let $`\varphi : A \to R` be a function on a monoid, $`a : \alpha \to A` a word indexed by a finite
set $`s` of positions in a linear order, and $`f : \alpha \to \beta` a map to a linear order that is
monotone on $`s`. The fibres of $`f` cut $`s` into consecutive intervals; multiplying the letters of
$`a` along each fibre, in increasing order, gives the grouped word {name}`TauCeti.fiberProd` applied
to $`a`, $`s` and $`f`, indexed by the image $`f '' s`. Let $`\sigma_f \in \operatorname{NC}(s)` be
the partition of $`s` into the fibres of $`f`.

The free cumulants of the grouped word are sums of free cumulants of the original word: for every
noncrossing partition $`\rho` of $`f '' s`,
$`\kappa_{\rho}(\operatorname{fiberProd}(a, s, f)) = \sum_{\pi \in \operatorname{NC}(s),\ \pi \sqcup \sigma_f = \hat{\rho}} \kappa_{\pi}(a)`,
where $`\hat{\rho}` is the pullback of $`\rho` along $`f` and the join is taken in
$`\operatorname{NC}(s)`. For $`\rho` the partition into one part this is the formula
$`\kappa_m(A_1, \ldots, A_m) = \sum_{\pi \in \operatorname{NC}(n),\ \pi \sqcup \sigma = 1_n} \kappa_{\pi}(a_1, \ldots, a_n)`
for cumulants whose arguments $`A_j` are products of consecutive letters, the key step towards the
characterisation of freeness by the vanishing of mixed cumulants.

The proof identifies the block moments of $`\hat{\rho}` with those of $`\rho`, so that both sides
satisfy the moment–cumulant formula on $`\operatorname{NC}(f '' s)`, and then uses that pulling back
is an order isomorphism of $`\operatorname{NC}(f '' s)` onto the upper interval $`[\sigma_f, 1_s]`
of $`\operatorname{NC}(s)`.

## Main definitions

* {name}`TauCeti.fiberProd` applied to $`a`, $`s` and $`f` — the word indexed by $`f '' s` whose
  letter at $`y` is the product, in increasing order, of the letters of $`a` at the positions of
  $`s` over $`y`.

## Main results

* {forward}`TauCeti.partitionMoment_comap` — the block moment of the pullback of a partition $`P` of
  $`f '' s` is the block moment of $`P` for the grouped word.
* {forward}`TauCeti.partitionCumulant_fiberProd` —
  $`\kappa_{\rho}(\operatorname{fiberProd}(a, s, f)) = \sum_{\pi \sqcup \sigma_f = \hat{\rho}} \kappa_{\pi}(a)`.
* {forward}`TauCeti.freeCumulant_fiberProd` and
  {forward}`TauCeti.freeCumulant_fiberProd_eq_sum_prod` — the free cumulant of the grouped word is
  $`\sum_{\pi \sqcup \sigma_f = 1_s} \kappa_{\pi}(a)`, and in multiplicative form
  $`\sum_{\pi \sqcup \sigma_f = 1_s} \prod_{B \in \pi} \kappa_B(a)`.
* {forward}`TauCeti.freeCumulant_comp_of_strictMonoOn` — for injective $`f` no letters are grouped,
  so free cumulants are invariant under increasing relabelling of the positions; in particular
  {forward}`TauCeti.freeCumulant_eq_freeCumulant_comp_orderEmbOfFin` — every free cumulant is a
  cumulant $`\kappa_n` of a word indexed by {forward_lean}`Fin n`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Theorem 11.12.
* M. Krawczyk, R. Speicher, _Combinatorics of free cumulants_, J. Combin. Theory Ser. A 90
  (2000), 267–292.
-/

public section

open Finset

namespace TauCeti

variable {R A α β : Type*} [LinearOrder α] {s : Finset α} {f : α → β}

section FiberProd

variable [Monoid A] [DecidableEq β]

/-- The word obtained from {lean}`a` by grouping along the fibres of {lean}`f`: its letter at
{lean}`y` is the product $`a_{x_1} \cdot \cdots \cdot a_{x_k}` over the positions
$`x_1 < \cdots < x_k` of {lean}`s` with $`f x_i = y`. When {lean}`β` is linearly ordered and
{lean}`f` is monotone on {lean}`s` these positions are consecutive in {lean}`s`. -/
def fiberProd (a : α → A) (s : Finset α) (f : α → β) (y : β) : A :=
  ({x ∈ s | f x = y}.sort.map a).prod

/-- Unfolding of the word grouped along the fibres of {lean}`f`. -/
theorem fiberProd_def (a : α → A) (s : Finset α) (f : α → β) (y : β) :
    fiberProd a s f y = ({x ∈ s | f x = y}.sort.map a).prod := by
  rw [fiberProd]

end FiberProd

variable [LinearOrder β]

section Moment

variable [Monoid A]

/-- For {lean}`f` monotone on {lean}`s`, the product of a word along the positions of {lean}`s` over
a set {lean}`C` is the product of the word grouped along the fibres of {lean}`f` over the values of
{lean}`f` at those positions. -/
private theorem prod_map_sort_filter_eq (hf : MonotoneOn f s) (a : α → A) (C : Finset β) :
    ({x ∈ s | f x ∈ C}.sort.map a).prod =
      (({x ∈ s | f x ∈ C}.image f).sort.map (fiberProd a s f)).prod := by
  rw [prod_map_sort_eq_prod_map_sort_image (hf.mono (coe_subset.2 (filter_subset _ s)))]
  refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ((mem_sort _).1 hy)
  rw [fiberProd_def, filter_filter,
    filter_congr (s := s) (q := fun z => f z = f x) fun z _ =>
      ⟨And.right, fun h => ⟨h ▸ (mem_filter.1 hx).2, h⟩⟩]

variable [CommMonoid R]

/-- The block moment of the pullback along {lean}`f` of a partition {lean}`P` of $`f '' s` is the
block moment of {lean}`P` for the word grouped along the fibres of {lean}`f`. -/
theorem partitionMoment_comap (φ : A → R) (a : α → A) (hf : MonotoneOn f s)
    (P : Finpartition (s.image f)) :
    partitionMoment φ a (P.comap f) = partitionMoment φ (fiberProd a s f) P := by
  rw [partitionMoment_def, partitionMoment_def, Finpartition.prod_parts_comap]
  refine prod_congr rfl fun C hC => ?_
  rw [prod_map_sort_filter_eq hf, Finpartition.image_filter_mem_of_mem_parts hC]

end Moment

section Cumulant

variable [CommRing R] [Monoid A] (φ : A → R) (a : α → A)

/-- _Free cumulants with products as arguments_: the free cumulant of a noncrossing partition
{lean}`ρ` of $`f '' s` for the word grouped along the fibres of {lean}`f` is the sum of the free
cumulants of the noncrossing partitions $`\pi` of {lean}`s` whose join with the partition
$`\sigma_f` of {lean}`s` into the fibres of {lean}`f` is the pullback of {lean}`ρ`. -/
theorem partitionCumulant_fiberProd (hf : MonotoneOn f s)
    (ρ : NoncrossingPartition (s.image f)) :
    partitionCumulant φ (fiberProd a s f) ρ =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ =
        NoncrossingPartition.comap hf ρ, partitionCumulant φ a π := by
  set e := NoncrossingPartition.comap hf
  -- Both sides satisfy the moment–cumulant formula on `NC(f '' s)`.
  refine (congrFun (eq_partitionCumulant_of_forall_sum_Iic φ (fiberProd a s f)
    (fun ρ => ∑ π : NoncrossingPartition s with π ⊔ e ⊥ = e ρ, partitionCumulant φ a π)
    fun ρ => ?_) ρ).symm
  -- A partition `π` of `s` contributes to the term of `ρ' ≤ ρ` with `π ⊔ σ_f = ρ̂'` exactly when
  -- `π ≤ ρ̂`, and then `ρ'` is unique.
  rw [sum_comm' (t' := Iic (e ρ))
      (s' := fun π => {ρ' ∈ Iic ρ | π ⊔ e ⊥ = e ρ'}) fun ρ' π => by
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    exact ⟨fun ⟨h, hπ⟩ => ⟨⟨h, hπ⟩, le_sup_left.trans (hπ.trans_le (e.monotone h))⟩,
      fun ⟨h, _⟩ => h⟩]
  rw [← partitionMoment_comap φ a hf, ← NoncrossingPartition.coe_comap hf,
    ← sum_Iic_partitionCumulant]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨ρ₀, hρ₀⟩ :=
    (NoncrossingPartition.exists_comap_eq_iff (hf := hf)).2 (le_sup_right (a := π))
  have hρ₀ρ : ρ₀ ≤ ρ :=
    e.le_iff_le.1 (hρ₀.trans_le (sup_le (mem_Iic.1 hπ) (e.monotone bot_le)))
  rw [show {ρ' ∈ Iic ρ | π ⊔ e ⊥ = e ρ'} = {ρ₀} by
      ext ρ'
      rw [mem_filter, mem_Iic, mem_singleton, ← hρ₀, e.injective.eq_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hρ₀ρ, h.symm⟩⟩,
    sum_singleton]

/-- _Free cumulants with products as arguments_: the free cumulant of the word grouped along the
fibres of {lean}`f` is the sum of the free cumulants of the noncrossing partitions $`\pi` of
{lean}`s` whose join with the partition $`\sigma_f` of {lean}`s` into the fibres of {lean}`f` is the
partition into one part,
$`\kappa(\operatorname{fiberProd}(a, s, f)) = \sum_{\pi \sqcup \sigma_f = 1_s} \kappa_{\pi}(a)`. -/
theorem freeCumulant_fiberProd (hf : MonotoneOn f s) :
    freeCumulant φ (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        partitionCumulant φ a π := by
  rw [freeCumulant_def, partitionCumulant_fiberProd φ a hf, NoncrossingPartition.comap_top]

/-- _Free cumulants with products as arguments_, in multiplicative form:
$`\kappa(\operatorname{fiberProd}(a, s, f)) = \sum_{\pi \sqcup \sigma_f = 1_s} \prod_{B \in \pi} \kappa_B(a)`,
where $`\sigma_f` is the partition of {lean}`s` into the fibres of {lean}`f`. -/
theorem freeCumulant_fiberProd_eq_sum_prod (hf : MonotoneOn f s) :
    freeCumulant φ (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        ∏ B ∈ π.val.parts, freeCumulant φ a B := by
  simp_rw [freeCumulant_fiberProd φ a hf, partitionCumulant_eq_prod_freeCumulant]

/-- _Increasing relabelling_: for a map {lean}`e` that is strictly monotone on {lean}`s`, the free
cumulant of the word $`b \circ e` along {lean}`s` is the free cumulant of {lean}`b` along the image
$`e '' s`. -/
theorem freeCumulant_comp_of_strictMonoOn {e : α → β} (he : StrictMonoOn e s) (b : β → A) :
    freeCumulant φ (b ∘ e) s = freeCumulant φ b (s.image e) := by
  -- The fibres of `e` in `s` are singletons, so grouping along them changes nothing.
  have hfib : ∀ x ∈ s, {y ∈ s | e y = e x} = {x} := fun x hx =>
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, rfl⟩,
      fun y hy => he.injOn (mem_filter.1 hy).1 hx (mem_filter.1 hy).2⟩
  have hσ : NoncrossingPartition.comap he.monotoneOn ⊥ = ⊥ := by
    refine Subtype.ext <| Finpartition.ext_of_part fun x hx => ?_
    simp only [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot,
      Finpartition.part_comap_bot hx, hfib x hx]
    -- The part of `⊥` through `x` is the singleton `{x}`.
    exact (Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨x, hx, rfl⟩)
      (mem_singleton_self x)).symm
  have hb : Set.EqOn b (fiberProd (b ∘ e) s e) (s.image e) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    simp [fiberProd_def, hfib x hx]
  rw [freeCumulant_congr φ hb, freeCumulant_fiberProd φ (b ∘ e) he.monotoneOn, hσ]
  simp only [sup_bot_eq, filter_eq', mem_univ, ite_true, sum_singleton, freeCumulant_def]

/-- Relabelling the positions of {lean}`s` increasingly by {lean}`Fin #s`: the free cumulant of
{lean}`b` along {lean}`s` is the cumulant $`\kappa_n` of the word {lean}`b ∘ s.orderEmbOfFin rfl`,
which lists the letters of {lean}`b` at the positions of {lean}`s` in increasing order. -/
theorem freeCumulant_eq_freeCumulant_comp_orderEmbOfFin (b : α → A) (s : Finset α) :
    freeCumulant φ b s = freeCumulant φ (b ∘ s.orderEmbOfFin rfl) univ := by
  rw [freeCumulant_comp_of_strictMonoOn φ ((s.orderEmbOfFin rfl).strictMono.strictMonoOn _),
    image_orderEmbOfFin_univ]

end Cumulant

end TauCeti
