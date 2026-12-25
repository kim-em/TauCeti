/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.AlgebraicCard
import TauCeti.NumberTheory.Padics.Cardinality
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathcal{l}`-adic criterion for algebraicity of complex numbers

Using the continuum cardinality of $`\operatorname{PadicAlgCl}(\ell)`
({name}`TauCeti.Padic.cardinalMk_eq_continuum_of_isAlgebraic`) and the extension of transcendental
correspondences to field isomorphisms
$`\operatorname{PadicAlgCl}(\ell) \simeq_{\mathbb{Q}\text{-alg}} \mathbb{C}`
({name}`TauCeti.Complex.exists_algEquiv_apply_eq`), any complex number whose spectral norm
$`\|\iota x\|` is uniformly bounded across all ring isomorphisms
$`\iota : \mathbb{C} \simeq_{+*} \operatorname{PadicAlgCl}(\ell)` must be algebraic over
$`\mathbb{Q}`.

## Main results

* {forward}`TauCeti.isAlgebraic_of_forall_ringEquiv_norm_apply_le`: if $`x : \mathbb{C}` has
  uniformly bounded spectral norm $`\|\iota x\| \le c` across all ring isomorphisms
  $`\iota : \mathbb{C} \simeq_{+*} \operatorname{PadicAlgCl}(\ell)`, then $`x` is algebraic over
  $`\mathbb{Q}`.

## References

* E. Steinitz, _Algebraische Theorie der Körper_, J. Reine Angew. Math. *137* (1910), 167–309.
* Adapted from the source's lemma New.isAlgebraic\_of\_norm\_complexToCp\_le in the file
  src/Lib/General/NumberTheory/PadicLimitsValuation.lean of
  [grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti

/-- *{lean}`ℓ`-adic criterion for algebraicity of complex numbers.* Let {lean}`ℓ` be a prime. If the
spectral norms $`\|\iota x\|` of $`x : \mathbb{C}` under all ring isomorphisms
$`\iota : \mathbb{C} \simeq_{+*} \operatorname{PadicAlgCl}(\ell)` have a common upper bound
{lean}`c`, then {lean}`x` is algebraic over $`\mathbb{Q}`. -/
theorem isAlgebraic_of_forall_ringEquiv_norm_apply_le {ℓ : ℕ} [Fact ℓ.Prime] {x : ℂ} {c : ℝ}
    (h_bound : ∀ ι : ℂ ≃+* PadicAlgCl ℓ, ‖ι x‖ ≤ c) : IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨y, hy, hcy⟩ : ∃ y : PadicAlgCl ℓ, ¬IsAlgebraic ℚ y ∧ c < ‖y‖ :=
    ((Algebraic.countable ℚ (PadicAlgCl ℓ)).dense_compl ℚ_[ℓ]).exists_mem_open
      (isOpen_Ioi.preimage continuous_norm) (NormedField.exists_lt_norm _ c)
  obtain ⟨φ, hφ⟩ := TauCeti.Complex.exists_algEquiv_apply_eq
    (TauCeti.Padic.cardinalMk_eq_continuum_of_isAlgebraic ℓ (PadicAlgCl ℓ)) hy hx
  exact hcy.not_ge (by simpa [← hφ] using h_bound φ.symm.toRingEquiv)

end TauCeti

end
