/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.RingTheory.Idempotents.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# Cuspidal types

Let $`R` be a commutative semiring, $`K` an $`R`-algebra, $`J` a subgroup of
$`\operatorname{GL}(n, R)` and $`\chi` a character of $`J`. For an idempotent $`\varepsilon` of
$`M_n(K)`, the matrices $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` form the unipotent
radical of the parabolic subgroup of $`\operatorname{GL}(n, K)` stabilising the column space $`W` of
$`\varepsilon`: they are the invertible matrices acting trivially on $`W` and on $`K^n / W`. The
pair $`(J, \chi)` is a _cuspidal type_ relative to $`K` if $`\chi` is nontrivial on the part of each
of these unipotent radicals that lies in $`J`, for every idempotent $`\varepsilon \ne 0, 1`.

In the typical case $`R` is the ring of integers of a nonarchimedean local field $`K` and $`J` is a
compact open subgroup; cuspidal types are used there to make the contributions of proper
parabolic subgroups to a trace formula vanish.

## Main definitions

* {forward}`TauCeti.IsCuspidalType` $`K` $`\chi`: the character $`\chi` of a subgroup
  $`J \le \operatorname{GL} n R` is a cuspidal type relative to the $`R`-algebra $`K`.

## Main results

* {forward}`TauCeti.isCuspidalType_iff_mul_eq`: the unipotent radical of $`\varepsilon` described by
  the equations $`\varepsilon \cdot X = X` and $`X \cdot \varepsilon = 0` on $`X = j - 1`.
* {forward}`TauCeti.IsCuspidalType.of_comp`, {forward}`TauCeti.isCuspidalType_comp_iff`: composing
  $`\chi` with a homomorphism, injective for the converse.
* {forward}`TauCeti.IsCuspidalType.of_comp_inclusion`: a cuspidal type on a subgroup gives one on
  every larger subgroup to which the character extends.

## References

* C. J. Bushnell and P. C. Kutzko, _The admissible dual of $`\operatorname{GL}(N)` via compact open
  subgroups_, Annals of Mathematics Studies 129 (1993), for types of $`\operatorname{GL}(N)` over a
  local field.
* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  $`L`-functions (the file Lib/Shimura/HeckeTower/HeckeData.lean of that project, the source's
  definition New.Variety.IsCuspidalType), {url}`https://github.com/lsernau/grh-lean` (Apache 2.0),
  for the notion of cuspidal type used here.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] (K : Type*) [Ring K]
  [Algebra R K] {M N : Type*} [MulOneClass M] [MulOneClass N] {J : Subgroup (GL n R)}

/-- A character {lean}`χ` of a subgroup $`J \le \operatorname{GL} n R` is a *cuspidal type* relative
to an {lean}`R`-algebra {lean}`K` if for every idempotent $`\varepsilon \ne 0, 1` of $`M_n(K)` some
$`j \in J` of the form $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)`, read over {lean}`K`, has
$`\chi j \ne 1`. That is, {lean}`χ` is nontrivial on the intersection of {lean}`J` with the
unipotent radical of the parabolic subgroup of {lean}`GL n K` stabilising the column space of
$`\varepsilon`. -/
def IsCuspidalType (χ : J →* M) : Prop :=
  ∀ ε : Matrix n n K, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
    ∃ j : J, (∃ Y : Matrix n n K,
      ((j : GL n R) : Matrix n n R).map (algebraMap R K) = 1 + ε * Y * (1 - ε)) ∧ χ j ≠ 1

variable {K}

/-- The defining property of a cuspidal type. -/
theorem isCuspidalType_iff {χ : J →* M} :
    IsCuspidalType K χ ↔ ∀ ε : Matrix n n K, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
      ∃ j : J, (∃ Y : Matrix n n K,
        ((j : GL n R) : Matrix n n R).map (algebraMap R K) = 1 + ε * Y * (1 - ε)) ∧ χ j ≠ 1 :=
  Iff.rfl

/-- A cuspidal type in terms of $`X = j - 1`: for an idempotent $`\varepsilon`, the matrices
$`\varepsilon \cdot Y \cdot (1 - \varepsilon)` are those $`X` with $`\varepsilon \cdot X = X` and
$`X \cdot \varepsilon = 0` ({name}`TauCeti.upperBlocks`), the endomorphisms with values in the
column space of $`\varepsilon` that vanish on it. -/
theorem isCuspidalType_iff_mul_eq {χ : J →* M} :
    IsCuspidalType K χ ↔ ∀ ε : Matrix n n K, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
      ∃ j : J, ε * (((j : GL n R) : Matrix n n R).map (algebraMap R K) - 1) =
          ((j : GL n R) : Matrix n n R).map (algebraMap R K) - 1 ∧
        (((j : GL n R) : Matrix n n R).map (algebraMap R K) - 1) * ε = 0 ∧ χ j ≠ 1 := by
  refine forall₄_congr fun ε hε _ _ ↦ exists_congr fun j ↦ ?_
  -- The image `g` of `j` among the units of `M_n(K)` lies in the range of `hε.radicalHom`.
  set g := Units.map ((algebraMap R K).mapMatrix (m := n) : Matrix n n R →* Matrix n n K)
    (j : GL n R)
  have hg : (g : Matrix n n K) = ((j : GL n R) : Matrix n n R).map (algebraMap R K) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply]
  rw [← and_assoc, ← hg, ← mem_upperBlocks_iff (k := R), ← hε.mem_range_radicalHom_iff,
    MonoidHom.mem_range]
  refine and_congr_left' ⟨fun ⟨Y, hY⟩ ↦ ⟨.ofAdd Y, Units.ext ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y.toAdd, ?_⟩⟩
  · rw [hε.coe_radicalHom, toAdd_ofAdd, hY]
  · rw [← hy, hε.coe_radicalHom]

/-- If the composite of {lean}`χ` with a homomorphism {lean}`f` is a cuspidal type, so is {lean}`χ`.
-/
theorem IsCuspidalType.of_comp {χ : J →* M} {f : M →* N} (h : IsCuspidalType K (f.comp χ)) :
    IsCuspidalType K χ := fun ε hε h₀ h₁ ↦
  let ⟨j, hj, hχ⟩ := h ε hε h₀ h₁
  ⟨j, hj, fun h' ↦ hχ (by rw [MonoidHom.comp_apply, h', map_one])⟩

/-- Composing a character with an injective homomorphism does not change whether it is a cuspidal
type. -/
@[simp]
theorem isCuspidalType_comp_iff {χ : J →* M} {f : M →* N} (hf : Function.Injective f) :
    IsCuspidalType K (f.comp χ) ↔ IsCuspidalType K χ :=
  ⟨IsCuspidalType.of_comp, fun h ε hε h₀ h₁ ↦
    let ⟨j, hj, hχ⟩ := h ε hε h₀ h₁
    ⟨j, hj, fun h' ↦ hχ (hf (by rw [← MonoidHom.comp_apply, h', map_one]))⟩⟩

/-- *Cuspidal types extend to larger subgroups.* If $`J \le J'` and the restriction to {lean}`J` of
a character {lean}`χ` of {lean}`J'` is a cuspidal type, then so is {lean}`χ`. -/
theorem IsCuspidalType.of_comp_inclusion {J' : Subgroup (GL n R)} (hJ : J ≤ J') {χ : J' →* M}
    (h : IsCuspidalType K (χ.comp (Subgroup.inclusion hJ))) : IsCuspidalType K χ :=
  fun ε hε h₀ h₁ ↦
    let ⟨j, hj, hχ⟩ := h ε hε h₀ h₁
    ⟨Subgroup.inclusion hJ j, by rwa [Subgroup.coe_inclusion], by rwa [MonoidHom.comp_apply] at hχ⟩

end TauCeti
