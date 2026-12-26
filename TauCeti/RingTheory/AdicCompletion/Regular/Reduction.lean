/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.QuotSMulTop

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms modulo a regular element and principal-adic completion

Let $`r` be an element of a commutative ring $`R` and $`M` an $`R`-module on which $`r` is regular.
A linear map $`f : N \to M` which is bijective modulo $`r` is then bijective modulo every power
$`r^n` ({name}`IsSMulRegular.bijective_quotSMulTop_map_pow`, in
{module}`TauCeti.RingTheory.QuotSMulTop`), so it induces an isomorphism of $`(r)`-adic completions
({forward}`IsSMulRegular.bijective_adicCompletion_map`). The typical $`f` is the map $`R^t \to M`
given by lifts of a basis of $`M / r M` over $`R / r`: then each $`M / r^n M` is isomorphic to
$`(R / r^n)^t`, and the completion of $`M` to the $`t`-th power of the completion of $`R`.

The completion of $`M` only sees $`M` modulo $`D = \bigcap_n r^n M`, the kernel of $`M \to \hat{M}`
({name}`AdicCompletion.ker_of`). Regularity of $`r` makes $`D` divisible by $`r`
({name (scope := "TauCeti.RingTheory.Regular.IsSMulRegular")}`IsSMulRegular.smul_iInf_pow_smul_top`).
If $`N` is $`(r)`-adically Hausdorff, then $`f` is injective and its range $`P` meets $`D`
trivially; multiplication by $`r` is bijective on $`M / (P + D)`
({name}`IsSMulRegular.bijective_smul_quotient_range_sup_iInf`, in
{module}`TauCeti.RingTheory.QuotSMulTop`) and on the cokernel of $`M \to \hat{M}`
({forward}`IsSMulRegular.bijective_smul_quotient_range_adicCompletionOf`). These two quotients
record what a lattice of lifts and the completion fail to see; neither inclusion $`P \to M` nor
$`M \to \hat{M}` need split.

When $`R` is a $`\mathbb{Z}_p`-algebra and $`r = p`, the intersection $`D` is the maximal divisible
subgroup of $`M` and every quotient on which $`p` acts bijectively is uniquely divisible
({module -checked}`TauCeti.GroupTheory.Divisible.LocalizationAtPrime`). For a torsion-free
$`\mathbb{Z}_p`-module $`T` with $`T / p T` of finite dimension $`t`, these results give
$`T / p^n T \simeq (\mathbb{Z}_p / p^n)^t`, a completion free of rank $`t`, completion kernel
$`\operatorname{Div}(T)`, a lattice $`P \simeq \mathbb{Z}_p^t` of lifts with
$`P \cap \operatorname{Div}(T) = 0`, and uniquely divisible quotients
$`T / (P + \operatorname{Div}(T))` and $`\hat{T} / T`.

## Main results

* {forward}`IsSMulRegular.bijective_adicCompletion_map`: a map bijective modulo $`r` is bijective on
  completions.
* {forward}`IsSMulRegular.injective_of_injective_quotSMulTop_map`,
  {forward}`IsSMulRegular.range_inf_iInf_pow_smul_top_eq_bot`: with a Hausdorff source, the lattice
  of lifts is a copy of the source meeting $`\bigcap_n r^n M` trivially.
* {forward}`IsSMulRegular.bijective_smul_quotient_range_adicCompletionOf`: $`r` is bijective on
  $`\hat{M} / M`.

## References

* C. Weibel, _The K-book: an introduction to algebraic K-theory_, proof of Proposition VI.7.3 and
  Warning VI.7.5.
* C. Weibel, _Algebraic K-theory of rings of integers in local and global fields_, Handbook of
  K-theory, Corollary 63.
-/

public section

open Function Submodule Pointwise

variable {R : Type*} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace IsSMulRegular

variable {r : R} (hM : IsSMulRegular M r) {f : N →ₗ[R] M}
include hM

/-- *Completion of a map bijective modulo a regular element.* If {lean}`r` is regular on {lean}`M`
and {lean}`f` is bijective modulo {lean}`r`, then {lean}`f` induces an isomorphism of $`(r)`-adic
completions. -/
theorem bijective_adicCompletion_map (hf : Bijective (QuotSMulTop.map r f)) :
    Bijective (AdicCompletion.map (Ideal.span {r}) f) := by
  refine ⟨AdicCompletion.map_injective_of_comap_pow_smul_top_le (k := 0) fun n ↦ ?_,
    AdicCompletion.map_surjective_of_mkQ_comp_surjective ?_⟩
  · simpa only [Nat.add_zero, Ideal.span_singleton_pow, ideal_span_singleton_smul] using
      hM.comap_pow_smul_top_le (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hf.1) n
  · rw [← LinearMap.range_eq_top, LinearMap.range_comp, map_mkQ_eq_top, sup_comm,
      ideal_span_singleton_smul]
    exact QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mp hf.2

/-- *The lattice of lifts.* If {lean}`r` is regular on {lean}`M`, {lean}`f` is injective modulo
{lean}`r`, and {lean}`N` is $`(r)`-adically Hausdorff, then {lean}`f` is injective. -/
theorem injective_of_injective_quotSMulTop_map [IsHausdorff (Ideal.span {r}) N]
    (hf : Injective (QuotSMulTop.map r f)) : Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  have hx' : x ∈ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R N) :=
    hM.comap_iInf_pow_smul_top_le hf (by simp [hx])
  simpa [IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton ‹_›] using hx'

/-- *The lattice of lifts meets $`\bigcap_n r^n M` trivially.* If {lean}`r` is regular on {lean}`M`,
{lean}`f` is injective modulo {lean}`r`, and {lean}`N` is $`(r)`-adically Hausdorff, then the range
of {lean}`f` meets $`\bigcap_n r^n M` only in $`0`. -/
theorem range_inf_iInf_pow_smul_top_eq_bot [IsHausdorff (Ideal.span {r}) N]
    (hf : Injective (QuotSMulTop.map r f)) :
    LinearMap.range f ⊓ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  have hx' : x ∈ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R N) := hM.comap_iInf_pow_smul_top_le hf hx
  rw [IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton ‹_›, mem_bot] at hx'
  simp [hx']

/-- *What the completion misses.* If {lean}`r` is regular on {lean}`M`, then multiplication by
{lean}`r` is bijective on the cokernel $`\hat{M} / M` of the map to the $`(r)`-adic completion. -/
theorem bijective_smul_quotient_range_adicCompletionOf :
    Bijective fun x : AdicCompletion (Ideal.span {r}) M ⧸
        LinearMap.range (AdicCompletion.of (Ideal.span {r}) M) ↦ r • x := by
  set I := Ideal.span {r}
  have hsup :=
    AdicCompletion.range_of_sup_smul_top_eq_top (I := I) (Submodule.fg_span_singleton r) M
  rw [ideal_span_singleton_smul] at hsup
  refine ⟨TauCeti.isSMulRegular_quotient_range_of_injective_quotSMulTop_map hM.adicCompletion ?_,
    surjective_smul_quotient_of_sup_smul_top_eq_top hsup le_rfl⟩
  · -- `of m ∈ r M̂` forces `m ∈ r M`.
    refine QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr ?_
    simpa only [I, ideal_span_singleton_smul] using
      AdicCompletion.comap_of_smul_top_le (Submodule.fg_span_singleton r) M

end IsSMulRegular
