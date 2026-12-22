/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Notation.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation of functions from a subgroup along a homomorphism

Given a subgroup $`K \le G`, a monoid homomorphism $`\operatorname{red} : K \to N`, and a function
$`F : N \to \alpha` into a type with zero, the function
$`\operatorname{inflateSubgroup}(K, \operatorname{red}, F) : G \to \alpha`
({forward}`Subgroup.inflateSubgroup`) pulls $`F` back along $`\operatorname{red}` on $`K` and
extends by $`0` outside $`K`. The resulting function is supported on $`K` and is left- and
right-invariant under multiplication by elements of the kernel $`\ker(\operatorname{red})`.

## Main definitions and results

* {forward}`Subgroup.inflateSubgroup`: inflation of $`F : N \to \alpha` along $`\operatorname{red}`
  (a monoid homomorphism from $`K` to $`N`), zero outside $`K`.
* {forward}`Subgroup.inflateSubgroup_of_mem`, {forward}`Subgroup.inflateSubgroup_of_notMem`:
  evaluation inside and outside $`K`.
* {forward}`Subgroup.support_inflateSubgroup_subset`: the support of
  $`\operatorname{inflateSubgroup}(K, \operatorname{red}, F)` is contained in $`K`.
* {forward}`Subgroup.inflateSubgroup_mul_left_of_mem_ker`,
  {forward}`Subgroup.inflateSubgroup_mul_right_of_mem_ker`: bi-invariance under
  $`\ker(\operatorname{red})`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/GaloisRep/BaseChange/ShintaniLift.lean][ShintaniLift] (the source's New.inflateConj),
generalized from $`\operatorname{GL}_n` over local fields to arbitrary groups and homomorphisms.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ShintaniLift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/ShintaniLift.lean
-/

public section

namespace Subgroup

variable {G N α : Type*} [Group G] [Group N] [Zero α] (K : Subgroup G) (red : K →* N) (F : N → α)

/-- Inflate a function $`F : N \to \alpha` along {lean}`red : K →* N` to {lean}`G`, extending by
$`0` outside {lean}`K`. -/
noncomputable def inflateSubgroup : G → α :=
  Function.extend (Subtype.val : K → G) (fun k ↦ F (red k)) 0

variable {K red F}

/-- On $`g \in K`, {lean}`K.inflateSubgroup red F g = F (red ⟨g, hg⟩)`. -/
@[simp]
theorem inflateSubgroup_of_mem {g : G} (hg : g ∈ K) :
    K.inflateSubgroup red F g = F (red ⟨g, hg⟩) :=
  Subtype.val_injective.extend_apply (fun k ↦ F (red k)) 0 ⟨g, hg⟩

/-- Outside {lean}`K`, {lean}`K.inflateSubgroup red F g = 0`. -/
@[simp]
theorem inflateSubgroup_of_notMem {g : G} (hg : g ∉ K) : K.inflateSubgroup red F g = 0 :=
  Function.extend_apply' (fun k ↦ F (red k)) (0 : G → α) g fun ⟨k, hk⟩ ↦ hg (hk ▸ k.property)

/-- The support of {lean}`K.inflateSubgroup red F` is contained in {lean}`K`. -/
theorem support_inflateSubgroup_subset : Function.support (K.inflateSubgroup red F) ⊆ (K : Set G) :=
  fun _ hg ↦ by_contra fun hnot ↦ hg (inflateSubgroup_of_notMem hnot)

/-- Left multiplication by {lean}`k ∈ red.ker` leaves {lean}`K.inflateSubgroup red F` unchanged. -/
theorem inflateSubgroup_mul_left_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    K.inflateSubgroup red F (k * g) = K.inflateSubgroup red F g := by
  by_cases hg : g ∈ K
  · have hkg : (k : G) * g ∈ K := mul_mem k.property hg
    rw [inflateSubgroup_of_mem hkg, inflateSubgroup_of_mem hg]
    have hmul : (⟨(k : G) * g, hkg⟩ : K) = k * ⟨g, hg⟩ := rfl
    rw [hmul, map_mul, MonoidHom.mem_ker.mp hk, one_mul]
  · rw [inflateSubgroup_of_notMem (fun h ↦ hg ((mul_mem_cancel_left k.property).mp h)),
      inflateSubgroup_of_notMem hg]

/-- Right multiplication by {lean}`k ∈ red.ker` leaves {lean}`K.inflateSubgroup red F` unchanged. -/
theorem inflateSubgroup_mul_right_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    K.inflateSubgroup red F (g * k) = K.inflateSubgroup red F g := by
  by_cases hg : g ∈ K
  · have hgk : g * (k : G) ∈ K := mul_mem hg k.property
    rw [inflateSubgroup_of_mem hgk, inflateSubgroup_of_mem hg]
    have hmul : (⟨g * (k : G), hgk⟩ : K) = ⟨g, hg⟩ * k := rfl
    rw [hmul, map_mul, MonoidHom.mem_ker.mp hk, mul_one]
  · rw [inflateSubgroup_of_notMem (fun h ↦ hg ((mul_mem_cancel_right k.property).mp h)),
      inflateSubgroup_of_notMem hg]

end Subgroup
