/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# The colength of a scaled module

Let $`M, \Theta` be submodules of a module $`V` over a commutative ring and $`c` a scalar. This file
bounds the colength $`\operatorname{length}((cM + \Theta) / \Theta)` of $`\Theta` in $`cM + \Theta`,
the length of the image $`\operatorname{map}(\operatorname{mkQ}(\Theta), c \cdot M)` of $`cM` in
$`V / \Theta`, by four colengths (the descent lemma). For submodules $`X, Y` the quotient $`X / Y`
is written $`X` modulo the {name}`Submodule.comap` of $`Y` along the {name}`Submodule.subtype` of
$`X`, that is $`X / (X \sqcap Y)`, which is $`X / Y` when $`Y \le X`. All lengths are
{name}`Module.length`, valued in {lean}`ℕ∞`; no finiteness is assumed.

The proof filters the image of $`cM` by the image of $`cM \sqcap U` (the colength identity
{name}`TauCeti.length_map_mkQ_eq_add_length_quotient`), bounds the latter through a submodule $`N`
containing $`cM \sqcap U` and a linear map $`\rho` on $`N` (the colength inequality
{name}`TauCeti.length_map_mkQ_le_length_quotient`, then {name}`TauCeti.length_quotient_sup_le` and
{name}`TauCeti.length_quotient_sup_le_of_ker_le`), and bounds the rest by a quotient of $`M`
({name}`TauCeti.length_quotient_smul_le`).

## Main results

* {forward}`TauCeti.length_map_mkQ_smul_le_add`: the descent lemma. Let $`c` be a scalar,
  $`M, \Theta, U, N, N_1, Z, Z'` submodules of $`V`, and $`\rho : N \to W` a linear map with kernel
  in $`Z'` and image in a submodule $`A'` of $`W`; let $`A` be any submodule of $`W`. If
  $`\operatorname{length}(M / (M \sqcap U + M \sqcap \Theta)) \le q`, $`cM \sqcap U \le N` and
  $`N_1, Z \le \Theta`, then
  $`\operatorname{length}((cM + \Theta) / \Theta) \le \operatorname{length}(A' / A) + \operatorname{length}(A / \rho(N_1)) + \operatorname{length}(Z' / Z) + q`.
* {forward}`TauCeti.length_map_mkQ_pow_smul_le_add`: the same for $`c = \varpi^e`, with the
  hypothesis on $`M` given by a submodule $`M_U \le M \sqcap U` and elements $`t_1, \ldots, t_p` of
  $`M \sqcap \Theta` with $`\operatorname{length}(M / (M_U + \sum_i R t_i)) \le q`.

## References

The descent lemma, with $`c = \varpi^e` for a uniformiser $`\varpi` of a discrete valuation ring and
$`M, \Theta` lattices, is the form in which L. Alpöge's Lean formalization of the Riemann hypothesis
for Dirichlet L-functions (https://github.com/leanprover-community/riemann-hypothesis) bounds the
index of two lattices.
-/

public section

open scoped Pointwise

namespace TauCeti

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- *The descent lemma.* Let {lean}`c` be a scalar and $`M, \Theta, U` submodules of {lean}`V` with
$`\operatorname{length}(M / (M \sqcap U + M \sqcap \Theta)) \le q`. Let $`N_1, Z \le \Theta` and
{lean}`Z'` be submodules, {lean}`N` a submodule containing $`cM \sqcap U`, and $`\rho : N \to W` a
linear map whose kernel lies in {lean}`Z'` and whose image lies in a submodule {lean}`A'` of
{lean}`W`; let {lean}`A` be any submodule of {lean}`W`. Then, in {lean}`ℕ∞`,
$`\operatorname{length}((cM + \Theta) / \Theta) \le \operatorname{length}(A' / A) + \operatorname{length}(A / \rho(N_1)) + \operatorname{length}(Z' / Z) + q`,
where $`\rho(N_1)` is the image of $`N \sqcap N_1` and each quotient $`X / Y` is
$`X / (X \sqcap Y)`. When $`N_1, Z' \le N`, $`Z \le Z'` and $`\rho(N_1) \le A \le A'`, these are the
quotients $`A' / A`, $`A / \rho(N_1)` and $`Z' / Z`. -/
theorem length_map_mkQ_smul_le_add {M Θ U N N₁ Z Z' : Submodule R V} {c : R} {q : ℕ∞}
    {ρ : ↥N →ₗ[R] W} {A A' : Submodule R W}
    (hq : Module.length R (↥M ⧸ (M ⊓ U ⊔ M ⊓ Θ).comap M.subtype) ≤ q)
    (hU : c • M ⊓ U ≤ N) (hN₁ : N₁ ≤ Θ) (hZ : Z ≤ Θ)
    (hker : LinearMap.ker ρ ≤ Z'.comap N.subtype) (hρ : LinearMap.range ρ ≤ A') :
    Module.length R ((c • M).map Θ.mkQ) ≤
      Module.length R (↥A' ⧸ A.comap A'.subtype) +
        Module.length R (↥A ⧸ ((N₁.comap N.subtype).map ρ).comap A.subtype) +
        Module.length R (↥Z' ⧸ Z.comap Z'.subtype) + q := by
  rw [length_map_mkQ_eq_add_length_quotient Θ (inf_le_left : c • M ⊓ U ≤ c • M)]
  calc _ ≤ Module.length R (↥Z' ⧸ Z.comap Z'.subtype) +
        (Module.length R (↥A' ⧸ A.comap A'.subtype) +
          Module.length R (↥A ⧸ ((N₁.comap N.subtype).map ρ).comap A.subtype)) + q := by
        gcongr
        · exact (length_map_mkQ_le_length_quotient (sup_le hN₁ hZ) hU).trans
            ((length_quotient_sup_le N N₁ Z Z').trans
              (add_le_add le_rfl (length_quotient_sup_le_of_ker_le hker hρ)))
        · exact (length_quotient_smul_le c M U Θ).trans hq
    _ = _ := by ring

/-- *The descent lemma for $`\varpi^e`.* Let $`M, \Theta, U` be submodules of {lean}`V`,
$`M_U \le M \sqcap U` a submodule and $`t_1, \ldots, t_p` elements of $`M \sqcap \Theta` with
$`\operatorname{length}(M / (M_U + \sum_i R t_i)) \le q`. Let $`N_1, Z \le \Theta` and {lean}`Z'` be
submodules, {lean}`N` a submodule containing $`\varpi^e M \sqcap U`, and $`\rho : N \to W` a linear
map whose kernel lies in {lean}`Z'` (for instance equals it) and whose image lies in a submodule
{lean}`A'` of {lean}`W`; let {lean}`A` be any submodule of {lean}`W`. Then, in {lean}`ℕ∞`,
$`\operatorname{length}((\varpi^e M + \Theta) / \Theta) \le \operatorname{length}(A' / A) + \operatorname{length}(A / \rho(N_1)) + \operatorname{length}(Z' / Z) + q`,
with the quotients read as in {name}`TauCeti.length_map_mkQ_smul_le_add`, of which this is the case
$`c = \varpi^e`. Here {lean}`ϖ` is any scalar, for instance a uniformiser of a discrete valuation
ring. -/
theorem length_map_mkQ_pow_smul_le_add {M Θ U M_U N N₁ Z Z' : Submodule R V} {ϖ : R} {e p : ℕ}
    {t : Fin p → V} {q : ℕ∞} {ρ : ↥N →ₗ[R] W} {A A' : Submodule R W} (hMU : M_U ≤ M ⊓ U)
    (ht : ∀ i, t i ∈ M ⊓ Θ)
    (hq : Module.length R (↥M ⧸ (M_U ⊔ Submodule.span R (Set.range t)).comap M.subtype) ≤ q)
    (hU : ϖ ^ e • M ⊓ U ≤ N) (hN₁ : N₁ ≤ Θ) (hZ : Z ≤ Θ)
    (hker : LinearMap.ker ρ ≤ Z'.comap N.subtype) (hρ : LinearMap.range ρ ≤ A') :
    Module.length R ((ϖ ^ e • M).map Θ.mkQ) ≤
      Module.length R (↥A' ⧸ A.comap A'.subtype) +
        Module.length R (↥A ⧸ ((N₁.comap N.subtype).map ρ).comap A.subtype) +
        Module.length R (↥Z' ⧸ Z.comap Z'.subtype) + q :=
  length_map_mkQ_smul_le_add ((length_quotient_anti (Submodule.comap_mono (sup_le_sup hMU
    (Submodule.span_le.2 (Set.range_subset_iff.2 ht))))).trans hq) hU hN₁ hZ hker hρ

end CommRing

end TauCeti
