/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SaturatedLattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Discriminants of saturated lattices

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, {forward_lean}`Ô` the integral ones,
$`\kappa` a finite set and $`m \mapsto m^*` the conjugate transpose for the complex conjugation of
$`\mathbb{A}_f`. A lattice $`L` of rank $`r` in $`\mathbb{A}_f^{\kappa}` has discriminant
$`d_r(L) \ge 1` as soon as $`B^* B` is integral for every $`\kappa \times r` matrix $`B` with
columns in $`L` ({name}`NumberField.FiniteAdeleRing.IsLatticeOfRank.one_le_latticeDiscriminant`).
For the saturated lattice of a subspace $`U \subset E^{\kappa}` for an adelic matrix $`H` with a
left inverse ({name}`NumberField.FiniteAdeleRing.saturatedLattice`), the columns $`m` of such a $`B`
have $`H m` integral, so its discriminant $`d_r(\operatorname{saturatedLattice}(U, H))`, for
$`r = \dim U`, is at least $`1` if $`m^* m` is integral for every $`m` with $`\dim U` columns and
$`H m` integral.

## Main declarations

* {forward}`NumberField.FiniteAdeleRing.one_le_latticeDiscriminant_saturatedLattice`: the
  discriminant of a saturated lattice is at least $`1`.

## References

* A formalization of this statement: the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (the source's lemma bounding sublattice discriminants from below in
  [New/Spanning/RemainingTerms/Discriminants.lean][Discriminants]).

[Discriminants]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/Discriminants.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {κ : Type*} [Fintype κ]

/-- *Discriminants of saturated lattices.* Let {lean}`H` be an adelic matrix with a left inverse
such that $`m^* m` is integral for every $`\kappa \times \dim U` adelic matrix $`m` with $`H m`
integral. Then the saturated lattice of {lean}`U` for {lean}`H` has discriminant at least $`1`. -/
theorem one_le_latticeDiscriminant_saturatedLattice {ι : Type*} [Fintype ι] [DecidableEq κ]
    {U : Submodule E (κ → E)} {H : Matrix ι κ 𝔸ᶠ[E]} (hH : ∃ H' : Matrix κ ι 𝔸ᶠ[E], H' * H = 1)
    (hm : ∀ m : Matrix κ (Fin (Module.finrank E U)) 𝔸ᶠ[E],
      (∀ i j, (H * m) i j ∈ integralAdeles (𝓞 E) E) →
        ∀ i j, ((m.map (finiteAdeleConj E))ᵀ * m) i j ∈ integralAdeles (𝓞 E) E) :
    1 ≤ latticeDiscriminant (Module.finrank E U) (saturatedLattice U H) :=
  (isLatticeOfRank_saturatedLattice hH).one_le_latticeDiscriminant fun B hB ↦
    hm B (mul_apply_mem_integralAdeles_of_col_mem_saturatedLattice hB)

end NumberField.FiniteAdeleRing
