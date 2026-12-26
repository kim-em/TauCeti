/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.Algebra.Module.LinearMap.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Telescope maps of sequences on derived complete modules

Let $`M` be a derived $`I`-complete module and $`a` a sequence of scalars. The telescope map
{forward}`TauCeti.seqTelescope` of $`M` and $`a`, $`(x_k) \mapsto (x_k - a_k \cdot x_{k+1})`, is
bijective as soon as some $`f \in I` divides the product of every $`m` consecutive terms of $`a`
({forward}`TauCeti.IsDerivedComplete.bijective_seqTelescope`). For a constant sequence
$`a = f \in I` and $`m = 1` this is the bijectivity of {name}`TauCeti.telescope` of $`M` and $`f`
that defines derived completeness. It shows for instance that a module that is derived complete
along $`q^m - 1` for some $`m \ge 1` has vanishing $`\lim` and $`\lim^1` for the tower
$`M \leftarrow(q - 1) M \leftarrow(q^2 - 1) M \leftarrow \cdots`, although its transitions are not
individually multiples of $`q^m - 1`.

## Implementation notes

The telescope map is $`1 - D` for the weighted shift $`D` = {name}`TauCeti.weightedShift` of $`M`
and $`a`. The power $`D^m` multiplies $`x_{k+m}` by the product of $`m` consecutive terms of $`a`
({name}`TauCeti.weightedShift_pow_apply`), so it is $`f` times an endomorphism of
$`\mathbb{N} \to M`, and $`1 - D^m` is bijective on the derived $`I`-complete module
$`\mathbb{N} \to M` ({name}`TauCeti.IsDerivedComplete.bijective_one_sub_smul`). By the geometric
series, $`1 - D^m` is $`1 - D` composed on either side with $`\sum_{i < m} D^i`, so $`1 - D` is
injective and surjective.

## References

* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N), in
  particular Lemma 15.93.1 (Tag 091P) for the telescope description of derived completeness.
-/

public section

open Finset Function

namespace TauCeti

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- On a derived {lean}`I`-complete module, the telescope map of a sequence {lean}`a` of scalars is
bijective if some $`f \in I` divides the product of every {lean}`m` consecutive terms of {lean}`a`.
-/
theorem IsDerivedComplete.bijective_seqTelescope {I : Ideal R} (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) {a : ℕ → R} {m : ℕ} (h : ∀ k, f ∣ ∏ j ∈ Ico k (k + m), a j) :
    Bijective (seqTelescope M a) := by
  choose g hg using h
  -- `Dᵐ` is `f` times the endomorphism `(xₖ) ↦ (gₖ • xₖ₊ₘ)`.
  have hDm : weightedShift M a ^ m = f • (LinearMap.pi fun k ↦ g k • LinearMap.proj (k + m)) := by
    ext x k
    simp [weightedShift_pow_apply, hg, mul_smul]
  have hbij : Bijective ⇑(1 - weightedShift M a ^ m) :=
    hDm ▸ (IsDerivedComplete.pi fun _ ↦ hM).bijective_one_sub_smul hf _
  rw [seqTelescope_eq_one_sub]
  have hpow : IsUnit (weightedShift M a ^ m - 1) := by
    simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hbij).neg
  have hsub := (weightedShift M a).sub_one_bijective_of_pow_sub_one_bijective
    ((Module.End.isUnit_iff _).mp hpow)
  apply (Module.End.isUnit_iff _).mp
  simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hsub).neg

end TauCeti
