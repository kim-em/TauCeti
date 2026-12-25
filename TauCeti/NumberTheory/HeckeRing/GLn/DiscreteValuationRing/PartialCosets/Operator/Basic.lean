/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial minuscule Hecke operators for $`\operatorname{GL}_n`

Let $`R` be a commutative ring with an algebra map to a field $`K`, let
$`K_0 = \operatorname{integralGL}(R, K, \operatorname{Fin}(n))`, and let $`\pi \in K^x`. For
$`r, j : \mathbb{N}`, the _partial minuscule Hecke operator_
{forward}`HeckeRing.GLn.partialMinusculeOperator` (applied to $`R`, $`\rho`, $`\pi`, $`r`, $`j`) of
a representation $`\rho` of $`\operatorname{GL}_n(K)` over a commutative semiring $`A` is the Hecke
operator at level $`K_0` of the indicator function of
{name}`HeckeRing.GLn.partialMinusculeCosets` (applied to $`R`, $`\pi`, $`n`, $`r`, $`j`). Inside
the minuscule double coset $`K_0 \eta_j K_0`, the cutoff $`r` selects the cosets $`g K_0` whose
lattice $`g R^n` contains the first $`r` standard basis vectors (equivalently, whose inverse
$`g^{-1}` has integral entries in its first $`r` columns). Varying $`r` interpolates between the
full minuscule Hecke operator ($`r = 0`) and the empty sum ($`r \ge n`, $`j > 0`), giving the
partial sums used in the staged Satake formula.

This file establishes the boundary cases, vanishing, and two-block parahoric invariance for
{forward (full := HeckeRing.GLn.partialMinusculeOperator)}`partialMinusculeOperator`:

* At $`r = 0`, it coincides with the full minuscule double coset operator $`[K_0 \eta_j K_0]`
  ({forward}`HeckeRing.GLn.partialMinusculeOperator_zero_left`).
* At $`j = 0`, it fixes every $`K_0`-invariant vector
  ({forward}`HeckeRing.GLn.partialMinusculeOperator_zero_right_apply`).
* When $`R` is a discrete valuation ring and $`\pi` is the image of its uniformizer $`\varpi`, it
  vanishes for $`0 < n \le r` and $`0 < j`
  ({forward}`HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`), and it maps every
  $`K_0`-invariant vector into the invariants of the two-block parahoric subgroup preserving the
  first $`r` coordinates modulo $`(\varpi)` unconditionally
  ({forward}`HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`).

## Main definitions

* {forward}`HeckeRing.GLn.partialMinusculeOperator`: the Hecke operator at level
  $`\operatorname{GL}_n(R)` of the indicator of {name}`HeckeRing.GLn.partialMinusculeCosets`
  (applied to $`R`, $`\pi`, $`n`, $`r`, $`j`).

## Main results

* {forward}`HeckeRing.GLn.partialMinusculeOperator_zero_left`: $`T_{0, j} = [K_0 \eta_j K_0]`.
* {forward}`HeckeRing.GLn.partialMinusculeOperator_zero_right_apply`: $`T_{r, 0} v = v` on
  $`K_0`-invariant vectors.
* {forward}`HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`: when $`R` is a discrete valuation
  ring and $`\pi` is the image of its uniformizer $`\varpi`, $`T_{r, j} = 0` for $`0 < n \le r` and
  $`0 < j`.
* {forward}`HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`: when $`R` is a
  discrete valuation ring and $`\pi` is the image of its uniformizer $`\varpi`, $`T_{r, j} v` is
  invariant under the two-block parahoric subgroup preserving the first $`r` coordinates modulo
  $`(\varpi)` for any $`K_0`-invariant vector $`v`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), Chapter 3.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean][HeckeDegrees] (the source's New.partialHecke,
the source's New.partialHecke_zero_eq_heckeGL, the source's New.partialHecke_zero_right, the
source's New.partialHecke_top_eq_zero, the source's New.partialHecke_mem_levelSpace), generalized
from $`\mathbb{C}`-representations of $`\operatorname{GL}_N(\operatorname{LocField}(w))` to
representations over any commutative semiring $`A` and any discrete valuation ring $`R` mapping to a
field $`K`, without finiteness hypotheses on the residue field.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeDegrees]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

section Basic

variable (R : Type*) [CommRing R] {K A W : Type*} [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- The partial minuscule Hecke operator $`T_{r, j}` of a representation {lean}`ρ` of
$`\operatorname{GL}_n(K)` at level $`\operatorname{GL}_n(R)`, defined as the Hecke operator of the
indicator of {lean}`partialMinusculeCosets R π n r j`. -/
noncomputable def partialMinusculeOperator (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (r j : ℕ) : Module.End A W :=
  ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1)

theorem partialMinusculeOperator_def (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (r j : ℕ) :
    partialMinusculeOperator R ρ π r j =
      ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1) :=
  (rfl)

/-- At $`r = 0`, {name}`partialMinusculeOperator` is the full minuscule double coset operator
$`[K_0 \eta_j K_0]`. -/
@[simp]
theorem partialMinusculeOperator_zero_left (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (j : ℕ) :
    partialMinusculeOperator R ρ π 0 j =
      ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_zero_left,
    Representation.doubleCosetOperator_def]

/-- At $`j = 0`, {name}`partialMinusculeOperator` fixes every $`\operatorname{GL}_n(R)`-invariant
vector. -/
theorem partialMinusculeOperator_zero_right_apply (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (r : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R ρ π r 0 v = v := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_zero_right]
  exact ρ.heckeOperator_indicator_self_apply hv

end Basic

section DiscreteValuationRing

variable {R K A W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ϖ : R} {π : Kˣ} {n : ℕ}

/-- When {lean}`R` is a discrete valuation ring and {lean}`π` is the image of its uniformizer
{lean}`ϖ`, for $`0 < n \le r` and $`0 < j`, {lean}`partialMinusculeCosets R π n r j` is empty, so
{lean}`partialMinusculeOperator R ρ π r j = 0`. -/
theorem partialMinusculeOperator_eq_zero_of_le (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ρ : Representation A (GL (Fin n) K) W) {r j : ℕ} (hn : 0 < n) (hr : n ≤ r) (hj : 0 < j) :
    partialMinusculeOperator R ρ π r j = 0 := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_eq_empty_of_le hϖ hπ hn hr hj,
    Set.indicator_empty, Representation.heckeOperator_def]
  simp

/-- When {lean}`R` is a discrete valuation ring and {lean}`π` is the image of its uniformizer
{lean}`ϖ`, on any $`\operatorname{GL}_n(R)`-invariant vector {lean}`v`,
{lean}`partialMinusculeOperator R ρ π r j v` is invariant under the two-block parahoric subgroup
preserving the first {lean}`r` coordinates modulo $`(\varpi)`. -/
theorem partialMinusculeOperator_apply_mem_weightSpace_parahoric (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (ρ : Representation A (GL (Fin n) K) W) (r j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R ρ π r j v ∈
      Representation.weightSpace
        (ρ.comp ((parahoricSubgroup
          (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < r then 0 else 1 : ℕ))
          (IsLocalRing.maximalIdeal R)).map
            (GeneralLinearGroup.map (algebraMap R K))).subtype) 1 := by
  classical
  rw [Representation.mem_weightSpace]
  rintro ⟨_, ⟨k, hk, rfl⟩⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply, one_smul]
  rw [partialMinusculeOperator_def,
    ← Representation.heckeOperator_apply_comp_inv_mul
      (fun _ _ hl ↦ partialMinusculeCosets_indicator_mul_right R π r j hl) hv]
  refine congrArg (fun f ↦ ρ.heckeOperator (integralGL R K (Fin n)) f v) (funext fun g ↦ ?_)
  simp [Set.indicator_apply, ← map_inv, mul_mem_partialMinusculeCosets_iff_left hϖ hπ (inv_mem hk)]

end DiscreteValuationRing

end HeckeRing.GLn
