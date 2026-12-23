/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.RingTheory.Subring.ResidueClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of linear characters over residue classes

For a subring $`R` and a unit $`g`, the residue class $`x_0 + g R^{\iota}` is a coset of the lattice
$`g R^{\iota}`, so by {name}`AddChar.setIntegral_vadd_addSubgroup_eq_zero` the integral over it of a
linear character $`x \mapsto \psi(\ell \cdot x)`, against any right-invariant measure on
$`\iota \to A`, vanishes as soon as $`\psi(\mathcal{l}_i g r) \ne 1` for some coordinate $`i` and
some $`r \in R`. This vanishing is the orthogonality input of Weyl differencing for quadratic Gauss
integrals over residue classes.

## Main results

* {forward}`Subring.setIntegral_addChar_dotProduct_residueClass_eq_zero`: integrals over a residue
  class of linear characters that are nontrivial on its lattice vanish.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
the source's lemma bounding the squared norm of a class Gauss sum in
[grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean][ClassGaussSums] of
[grh-lean](https://github.com/lsernau/grh-lean), commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic
PBC).

[ClassGaussSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Matrix
open scoped Pointwise

namespace Subring

variable {A ι : Type*} [Ring A] [Fintype ι] [MeasurableSpace A] [MeasurableAdd A]
  (R : Subring A) (ν : Measure (ι → A)) [ν.IsAddRightInvariant]
  (ψ : AddChar A Circle) (g : Aˣ) (x₀ : ι → A)

/-- *Integrals of linear characters over a class.* If the character $`x \mapsto \psi(\ell \cdot x)`
is nontrivial on the lattice $`g R^{\iota}`, as witnessed by $`\psi(\mathcal{l}_i g r) \ne 1` for
some $`r \in R`, then its integral over every class $`x_0 + g R^{\iota}` vanishes, for any
right-invariant measure {lean}`ν`. -/
theorem setIntegral_addChar_dotProduct_residueClass_eq_zero (ℓ : ι → A) {i : ι} {r : A}
    (hr : r ∈ R) (hψ : ψ (ℓ i * (g * r)) ≠ 1) :
    ∫ x in R.residueClass g x₀, (ψ (ℓ ⬝ᵥ x) : ℂ) ∂ν = 0 := by
  classical
  rw [R.residueClass_eq_vadd]
  refine AddChar.setIntegral_vadd_addSubgroup_eq_zero
    (ψ.compAddMonoidHom (AddMonoidHom.mk' (ℓ ⬝ᵥ ·) (dotProduct_add ℓ))) _ _ x₀
    (v := Pi.single i ((g : A) * r)) ?_ ?_
  · refine (R.mem_latticeMultiple g _).2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa [← mul_assoc] using hr
    · simp [hj]
  · simpa [dotProduct_single] using hψ

end Subring
